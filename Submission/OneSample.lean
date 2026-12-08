/-
The one-sample simulation theorem (see `Submission/Simulation.lean` for credits).
-/
import Submission.Simulation

namespace MPStandalone

open MeasureTheory ProbabilityTheory OAI.MatroidProphet
open scoped BigOperators

variable {n bits : ℕ}

/-- The one-sample simulation. -/
theorem oneSample_of_fixedVector {M : Matroid (Fin n)} {ν : Measure (Seed bits)}
    [IsProbabilityMeasure ν] {A : OnlineRule n bits} {B : Seed bits → Finset (Fin n)}
    {c : ℝ} (hfeas : Feasible M A) (hsim : Simulates A B)
    (hval : ∀ w : Weights n, (∀ e, 0 ≤ w e) →
      c * optimum M w ≤ ∑ r, ν.real {r} * worst A r w)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S V : Ω → Weights n) (R : Ω → Seed bits)
    (hS : Measurable S) (hV : Measurable V) (hR : Measurable R)
    (hSnn : ∀ᵐ ω ∂μ, ∀ e, 0 ≤ S ω e) (hVnn : ∀ᵐ ω ∂μ, ∀ e, 0 ≤ V ω e)
    (hind : iIndepFun (pairedCoordinates S V) μ)
    (hlaw : ∀ e, Measure.map (fun ω => S ω e) μ = Measure.map (fun ω => V ω e) μ)
    (hindR : IndepFun (fun ω => (S ω, V ω)) R μ)
    (hmap : Measure.map R μ = ν)
    (hint : Integrable (fun ω => optimum M (V ω)) μ)
    (π : Ω → ArrivalOrder n) (hπ : Measurable π) :
    Integrable (fun ω => reward A (R ω) (S ω) (V ω) (π ω)) μ ∧
      c * (∫ ω, optimum M (V ω) ∂μ) ≤ ∫ ω, reward A (R ω) (S ω) (V ω) (π ω) ∂μ := by
  classical
  have hSV : Measurable fun ω => (S ω, V ω) := hS.prodMk hV
  have hRewM : Measurable fun ω => reward A (R ω) (S ω) (V ω) (π ω) := by
    have h1 := measurable_uncurry_countable
      (fun (x : Seed bits × ArrivalOrder n) (y : Weights n × Weights n) =>
        reward A x.1 y.1 y.2 x.2) fun x => measurable_reward A x.1 x.2
    have h2 : Measurable fun ω => ((R ω, π ω), (S ω, V ω)) := (hR.prodMk hπ).prodMk hSV
    exact Measurable.comp (g := fun x : (Seed bits × ArrivalOrder n) × (Weights n × Weights n) =>
      reward A x.1.1 x.2.1 x.2.2 x.1.2) (f := fun ω => ((R ω, π ω), (S ω, V ω))) h1 h2
  have hRew : Integrable (fun ω => reward A (R ω) (S ω) (V ω) (π ω)) μ := by
    refine hint.mono' hRewM.aestronglyMeasurable ?_
    filter_upwards [hSnn, hVnn] with ω h1 h2
    rw [Real.norm_of_nonneg (reward_nonneg A _ _ _ _ h2)]
    exact reward_le_optimum hfeas _ _ _ _ h1 h2
  refine ⟨hRew, ?_⟩
  have hGM : ∀ r, Measurable fun ω => glue B r (S ω) (V ω) := fun r =>
    (measurable_glue B r).comp hSV
  have hGlaw : ∀ r, Measure.map (fun ω => glue B r (S ω) (V ω)) μ = Measure.map V μ :=
    fun r => map_glue_eq μ S V hS hV hind hlaw B r
  have hGnn : ∀ r, ∀ᵐ ω ∂μ, ∀ e, 0 ≤ glue B r (S ω) (V ω) e := by
    intro r
    filter_upwards [hSnn, hVnn] with ω h1 h2 e
    unfold glue
    split_ifs
    · exact h1 e
    · exact h2 e
  have hoptG : ∀ r, Integrable (fun ω => optimum M (glue B r (S ω) (V ω))) μ := by
    intro r
    have h1 : Integrable (optimum M) (Measure.map V μ) :=
      (integrable_map_measure (measurable_optimum M).aestronglyMeasurable hV.aemeasurable).2 hint
    rw [← hGlaw r] at h1
    exact (integrable_map_measure (measurable_optimum M).aestronglyMeasurable
      (hGM r).aemeasurable).1 h1
  have hφM : ∀ r, Measurable fun ω => worst A r (glue B r (S ω) (V ω)) := fun r =>
    (measurable_worst A r).comp (hGM r)
  have hφ : ∀ r, Integrable (fun ω => worst A r (glue B r (S ω) (V ω))) μ := by
    intro r
    refine (hoptG r).mono' (hφM r).aestronglyMeasurable ?_
    filter_upwards [hGnn r] with ω h
    rw [Real.norm_of_nonneg (worst_nonneg A r _ h)]
    exact worst_le_optimum hfeas r _ h
  have hψ : ∀ r, Integrable (fun ω => worst A r (V ω)) μ := by
    intro r
    refine hint.mono' ((measurable_worst A r).comp hV).aestronglyMeasurable ?_
    filter_upwards [hVnn] with ω h
    rw [Real.norm_of_nonneg (worst_nonneg A r _ h)]
    exact worst_le_optimum hfeas r _ h
  have hφψ : ∀ r, ∫ ω, worst A r (glue B r (S ω) (V ω)) ∂μ = ∫ ω, worst A r (V ω) ∂μ := by
    intro r
    have e1 := integral_map (hGM r).aemeasurable
      (measurable_worst A r).aestronglyMeasurable (μ := μ)
    have e2 := integral_map hV.aemeasurable
      ((measurable_worst A r).aestronglyMeasurable (μ := Measure.map V μ))
    rw [hGlaw r] at e1
    exact e1.symm.trans e2
  let ind : Seed bits → Ω → ℝ := fun r ω => if R ω = r then 1 else 0
  have hindM : ∀ r, Measurable (ind r) := fun r =>
    Measurable.ite (hR (measurableSet_singleton r)) measurable_const measurable_const
  have hindI : ∀ r, ∫ ω, ind r ω ∂μ = ν.real {r} := by
    intro r
    have h1 : ind r = (R ⁻¹' {r}).indicator 1 := by
      funext ω
      by_cases h : R ω = r <;> simp [ind, h]
    rw [h1, integral_indicator_one (hR (measurableSet_singleton r)), ← hmap,
      map_measureReal_apply hR (measurableSet_singleton r)]
  have hterm : ∀ r, ∫ ω, worst A r (glue B r (S ω) (V ω)) * ind r ω ∂μ =
      ν.real {r} * ∫ ω, worst A r (V ω) ∂μ := by
    intro r
    have hi : IndepFun (fun ω => worst A r (glue B r (S ω) (V ω))) (ind r) μ :=
      hindR.comp ((measurable_worst A r).comp (measurable_glue B r))
        (Measurable.ite (measurableSet_singleton r) measurable_const measurable_const :
          Measurable fun x : Seed bits => if x = r then (1 : ℝ) else 0)
    rw [hi.integral_fun_mul_eq_mul_integral (hφ r).aestronglyMeasurable
      (hindM r).aestronglyMeasurable, hindI r, hφψ r, mul_comm]
  have htermI : ∀ r, Integrable (fun ω => worst A r (glue B r (S ω) (V ω)) * ind r ω) μ := by
    intro r
    refine (hφ r).norm.mono' ((hφM r).mul (hindM r)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h : R ω = r <;> simp [ind, h]
  have hWst : (fun ω => worst A (R ω) (glue B (R ω) (S ω) (V ω))) =
      fun ω => ∑ r, worst A r (glue B r (S ω) (V ω)) * ind r ω := by
    funext ω
    simp [ind]
  have hWstInt : ∫ ω, worst A (R ω) (glue B (R ω) (S ω) (V ω)) ∂μ =
      ∑ r, ν.real {r} * ∫ ω, worst A r (V ω) ∂μ := by
    rw [hWst, integral_finsetSum _ fun r _ => htermI r]
    exact Finset.sum_congr rfl fun r _ => hterm r
  have hWstI : Integrable (fun ω => worst A (R ω) (glue B (R ω) (S ω) (V ω))) μ := by
    rw [hWst]
    exact integrable_finsetSum _ fun r _ => htermI r
  calc c * ∫ ω, optimum M (V ω) ∂μ
      = ∫ ω, c * optimum M (V ω) ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, ∑ r, ν.real {r} * worst A r (V ω) ∂μ := by
        refine integral_mono_ae (hint.const_mul c)
          (integrable_finsetSum _ fun r _ => (hψ r).const_mul _) ?_
        filter_upwards [hVnn] with ω h
        exact hval _ h
    _ = ∑ r, ν.real {r} * ∫ ω, worst A r (V ω) ∂μ := by
        rw [integral_finsetSum _ fun r _ => (hψ r).const_mul _]
        exact Finset.sum_congr rfl fun r _ => integral_const_mul _ _
    _ = ∫ ω, worst A (R ω) (glue B (R ω) (S ω) (V ω)) ∂μ := hWstInt.symm
    _ ≤ ∫ ω, reward A (R ω) (S ω) (V ω) (π ω) ∂μ :=
        integral_mono hWstI hRew fun ω => worst_glue_le_reward hsim _ _ _ _

end MPStandalone
