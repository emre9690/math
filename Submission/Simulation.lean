/-
One-sample simulation: a fixed-vector guarantee with a seed-determined sacrificed mask
implies the one-sample guarantee of the trusted statement.

Written from scratch for emre9690/math. The mathematical idea (glue the sample on the
sacrificed mask to the online value elsewhere) is Lemma 2.2 of OpenAI,
"One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary" (2026),
after Azar, Kleinberg and Weinberg.
-/
import Submission.MatroidProphetStatement

namespace MPStandalone

open MeasureTheory ProbabilityTheory OAI.MatroidProphet
open scoped BigOperators

variable {n bits : ℕ}

/-- The glued vector: the sample on the mask, the online value elsewhere. -/
def glue (B : Seed bits → Finset (Fin n)) (r : Seed bits) (s v : Weights n) : Weights n :=
  fun e => if e ∈ B r then s e else v e

/-- Worst reward over all arrival orders at a fixed vector and seed. -/
noncomputable def worst (A : OnlineRule n bits) (r : Seed bits) (w : Weights n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun π : ArrivalOrder n => reward A r w w π)

lemma mem_accepted {A : OnlineRule n bits} {r : Seed bits} {s v : Weights n}
    {π : ArrivalOrder n} {e : Fin n} :
    e ∈ accepted A r s v π ↔ decisionAt A r s v π (π.symm e) = true := by
  classical
  simp [accepted, acceptedThrough]

lemma reward_eq_sum (A : OnlineRule n bits) (r : Seed bits) (s v : Weights n)
    (π : ArrivalOrder n) :
    reward A r s v π = ∑ e, if decisionAt A r s v π (π.symm e) = true then v e else 0 := by
  classical
  unfold reward
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp [mem_accepted]

lemma measurable_history (π : ArrivalOrder n) (k : Fin n) :
    Measurable fun v : Weights n => history v π k := by
  unfold history
  refine measurable_pi_iff.mpr fun j => ?_
  exact measurable_const.prodMk (measurable_pi_apply _)

lemma measurable_decisionAt (A : OnlineRule n bits) (r : Seed bits) (π : ArrivalOrder n)
    (k : Fin n) : Measurable fun x : Weights n × Weights n => decisionAt A r x.1 x.2 π k := by
  unfold decisionAt
  have h : Measurable fun x : Weights n × Weights n =>
      ((r, (x.1, history x.2 π k)) : Seed bits × (Weights n × History n k)) :=
    measurable_const.prodMk (measurable_fst.prodMk ((measurable_history π k).comp measurable_snd))
  exact (A.measurable_decide k).comp h

lemma measurable_reward (A : OnlineRule n bits) (r : Seed bits) (π : ArrivalOrder n) :
    Measurable fun x : Weights n × Weights n => reward A r x.1 x.2 π := by
  simp_rw [reward_eq_sum]
  refine Finset.measurable_sum _ fun e _ => ?_
  refine Measurable.ite ?_ ((measurable_pi_apply e).comp measurable_snd) measurable_const
  exact (measurable_decisionAt A r π (π.symm e)) (measurableSet_singleton true)

lemma measurable_inf'_real {ι δ : Type*} [MeasurableSpace δ] {s : Finset ι} (hs : s.Nonempty)
    (f : ι → δ → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable fun x => s.inf' hs fun i => f i x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a
  | cons a s ha hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (hf a).inf ih

lemma measurable_sup'_real {ι δ : Type*} [MeasurableSpace δ] {s : Finset ι} (hs : s.Nonempty)
    (f : ι → δ → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable fun x => s.sup' hs fun i => f i x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a
  | cons a s ha hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (hf a).sup ih

lemma measurable_optimum (M : Matroid (Fin n)) : Measurable (optimum M) := by
  classical
  unfold optimum
  refine measurable_sup'_real _ _ fun I => ?_
  by_cases h : M.Indep (I : Set (Fin n))
  · simp only [h, ite_true]
    exact Finset.measurable_sum _ fun e _ => measurable_pi_apply e
  · simp only [h, ite_false]
    exact measurable_const

lemma measurable_worst (A : OnlineRule n bits) (r : Seed bits) : Measurable (worst A r) := by
  unfold worst
  refine measurable_inf'_real _ _ fun π => ?_
  exact (measurable_reward A r π).comp (measurable_id.prodMk measurable_id)

lemma reward_nonneg (A : OnlineRule n bits) (r : Seed bits) (s v : Weights n)
    (π : ArrivalOrder n) (hv : ∀ e, 0 ≤ v e) : 0 ≤ reward A r s v π :=
  Finset.sum_nonneg fun e _ => hv e

lemma reward_le_optimum {M : Matroid (Fin n)} {A : OnlineRule n bits} (hA : Feasible M A)
    (r : Seed bits) (s v : Weights n) (π : ArrivalOrder n)
    (hs : ∀ e, 0 ≤ s e) (hv : ∀ e, 0 ≤ v e) : reward A r s v π ≤ optimum M v := by
  classical
  have hI : M.Indep (accepted A r s v π : Set (Fin n)) := hA r s v π n hs hv
  unfold optimum
  refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ (accepted A r s v π)))
  simp [hI, reward]

lemma worst_le_reward (A : OnlineRule n bits) (r : Seed bits) (w : Weights n)
    (π : ArrivalOrder n) : worst A r w ≤ reward A r w w π :=
  Finset.inf'_le _ (Finset.mem_univ π)

lemma worst_nonneg (A : OnlineRule n bits) (r : Seed bits) (w : Weights n)
    (hw : ∀ e, 0 ≤ w e) : 0 ≤ worst A r w := by
  unfold worst
  rw [Finset.le_inf'_iff]
  exact fun π _ => reward_nonneg A r w w π hw

lemma worst_le_optimum {M : Matroid (Fin n)} {A : OnlineRule n bits} (hA : Feasible M A)
    (r : Seed bits) (w : Weights n) (hw : ∀ e, 0 ≤ w e) : worst A r w ≤ optimum M w :=
  (worst_le_reward A r w (1 : ArrivalOrder n)).trans (reward_le_optimum hA r w w 1 hw hw)

/-- For a fixed seed the glued vector has the law of the value vector. -/
lemma map_glue_eq {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S V : Ω → Weights n) (hS : Measurable S) (hV : Measurable V)
    (hind : iIndepFun (pairedCoordinates S V) μ)
    (hlaw : ∀ e, Measure.map (fun ω => S ω e) μ = Measure.map (fun ω => V ω e) μ)
    (B : Seed bits → Finset (Fin n)) (r : Seed bits) :
    Measure.map (fun ω => glue B r (S ω) (V ω)) μ = Measure.map V μ := by
  classical
  have hmeas : ∀ i, Measurable (pairedCoordinates S V i) := by
    rintro ⟨e, b⟩
    cases b
    · exact (measurable_pi_apply e).comp hV
    · exact (measurable_pi_apply e).comp hS
  have key : ∀ g : Fin n → Bool,
      Measure.map (fun ω (e : Fin n) => pairedCoordinates S V (e, g e) ω) μ =
        Measure.pi fun e => Measure.map (fun ω => V ω e) μ := by
    intro g
    have hinj : Function.Injective fun e : Fin n => (e, g e) := fun a b h => (Prod.mk.inj h).1
    have h1 := hind.precomp hinj
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun e => (hmeas (e, g e)).aemeasurable)] at h1
    rw [h1]
    congr 1
    funext e
    cases hg : g e
    · simp [pairedCoordinates]
    · simpa [pairedCoordinates] using hlaw e
  have h1 := key fun e => decide (e ∈ B r)
  have h2 := key fun _ => false
  have e1 : (fun ω => glue B r (S ω) (V ω)) =
      fun ω (e : Fin n) => pairedCoordinates S V (e, decide (e ∈ B r)) ω := by
    funext ω e
    by_cases h : e ∈ B r <;> simp [glue, pairedCoordinates, h]
  have e2 : V = fun ω (e : Fin n) => pairedCoordinates S V (e, false) ω := by
    funext ω e
    simp [pairedCoordinates]
  rw [e1, h1, ← h2, ← e2]

instance : MeasurableSingletonClass (ArrivalOrder n) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

lemma measurable_glue (B : Seed bits → Finset (Fin n)) (r : Seed bits) :
    Measurable fun x : Weights n × Weights n => glue B r x.1 x.2 := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : e ∈ B r
  · simp only [glue, h, ite_true]
    exact (measurable_pi_apply e).comp measurable_fst
  · simp only [glue, h, ite_false]
    exact (measurable_pi_apply e).comp measurable_snd

lemma measurable_uncurry_countable {α β γ : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ] (f : α → β → γ)
    (hf : ∀ a, Measurable (f a)) : Measurable fun x : α × β => f x.1 x.2 :=
  measurable_from_prod_countable_right hf

/-- Rule conditions that make the glued-vector simulation exact. -/
structure Simulates (A : OnlineRule n bits) (B : Seed bits → Finset (Fin n)) : Prop where
  glue : ∀ r s v π, accepted A r s v π = accepted A r (glue B r s v) (glue B r s v) π
  mask : ∀ r w π e, e ∈ accepted A r w w π → e ∉ B r

lemma worst_glue_le_reward {A : OnlineRule n bits} {B : Seed bits → Finset (Fin n)}
    (h : Simulates A B) (r : Seed bits) (s v : Weights n) (π : ArrivalOrder n) :
    worst A r (glue B r s v) ≤ reward A r s v π := by
  refine (worst_le_reward A r _ π).trans (le_of_eq ?_)
  unfold reward
  rw [← h.glue r s v π]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [h.glue r s v π] at he
  simp [MPStandalone.glue, h.mask r _ π e he]

end MPStandalone
