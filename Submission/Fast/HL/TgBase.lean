import Submission.Fast.HL.ChkAll
import Submission.Fast.HL.Dec
import Submission.Fast.HL.AlOut
import Submission.Fast.Assembly.Full

/-!
# Pieces for the per-target routine

`runP` of `seqL` over `l ++ [x]`, the union of found sets, the sets of a copied mask list, the transfer of
the checksum's and the stage's input predicates to a new state, and where the checksum and stage programs write.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

theorem tg_runP_seqL_snoc {w : ℕ} {ι β : Type} (k : ι → Prog (BitVec w) β) (ρ : ℕ → BitVec w) (x : ι) :
    ∀ (l : List ι) (p : ℕ), runP (seqL (l ++ [x]) k) ρ p =
      ((runP (seqL l k) ρ p).1 ++ [(x, (runP (k x) ρ (runP (seqL l k) ρ p).2).1)],
        (runP (k x) ρ (runP (seqL l k) ρ p).2).2)
  | [], p => by simp [seqL, runP_bind]
  | i :: is, p => by
    simp only [List.cons_append, seqL, runP_bind, runP_ret]
    rw [tg_runP_seqL_snoc k ρ x is]

theorem tg_foundU_snoc {n : ℕ} (rs : List (ℕ × TOut n)) (r : ℕ) (o : TOut n) :
    foundU (rs ++ [(r, o)]) = foundU rs ∪ o.sets := by
  induction rs with
  | nil => simp [foundU]
  | cons a rs ih =>
    simp only [List.cons_append, foundU, List.foldr_cons] at ih ⊢
    rw [ih, union_assoc]

theorem tg_any_snoc {n : ℕ} (rs : List (ℕ × TOut n)) (r : ℕ) (S : Finset (Finset (Fin n))) :
    (rs ++ [(r, TOut.found S)]).any (fun r => r.2.isYes) = rs.any (fun r => r.2.isYes) := by
  simp [List.any_append, TOut.isYes]

theorem tg_setOf_and (n x : ℕ) : setOf n (x &&& (2 ^ n - 1)) = setOf n x := by
  ext i; simp [setOf, Nat.testBit_and]

theorem tg_mset_append (n : ℕ) (l l' : List ℕ) : mset n (l ++ l') = mset n l ∪ mset n l' := by
  simp [mset, List.toFinset_append]

theorem tg_mset_copy (n : ℕ) (g : ℕ → ℕ) (k : ℕ) :
    mset n ((List.range k).map fun i => g i &&& (2 ^ n - 1)) = fset n g 0 k := by
  ext I
  simp only [mset, List.map_map, List.mem_toFinset, List.mem_map, List.mem_range, fset, mem_image, mem_Ico,
    Function.comp]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, ⟨Nat.zero_le _, hi⟩, by rw [tg_setOf_and]; rfl⟩
  · rintro ⟨i, ⟨-, hi⟩, rfl⟩; exact ⟨i, hi, by rw [tg_setOf_and]; rfl⟩

theorem tg_and_lt (x n : ℕ) : x &&& (2 ^ n - 1) < 2 ^ n :=
  lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos n) (by norm_num))

/-- The concrete arrays of the checksum. -/
def tgA : GA := ⟨1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20⟩

theorem tgA_low : tgA.Low := by simp [GA.Low, tgA]
theorem tgA_dis : tgA.Dis := by simp [GA.Dis, tgA]

def tgChkW (y : ℕ) : Bool := 400 ≤ y && y < 1300

set_option maxRecDepth 100000 in
theorem tg_chkM_wr_all : (wr (chkM tgA)).all tgChkW = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tg_chkM_sa_all : (sa (chkM tgA)).all (fun a => decide (a = 1 ∨ a = 3 ∨ 20 ≤ a ∧ a < 32)) = true := by
  decide +kernel

theorem tg_chkM_wr (y : ℕ) (h : y ∈ wr (chkM tgA)) : 400 ≤ y ∧ y < 1300 := by
  have := List.all_eq_true.mp tg_chkM_wr_all y h; simpa [tgChkW] using this

theorem tg_chkM_sa (a : ℕ) (h : a ∈ sa (chkM tgA)) : a = 1 ∨ a = 3 ∨ 20 ≤ a ∧ a < 32 := by
  have := List.all_eq_true.mp tg_chkM_sa_all a h; simpa using this

/-- Where the trials of a stage write. -/
def tgSW (y : ℕ) : Prop :=
  (400 ≤ y ∧ y ≤ 406) ∨ (904 ≤ y ∧ y ≤ 905) ∨ (909 ≤ y ∧ y ≤ 910) ∨ (1300 ≤ y ∧ y < 1400)

instance (y : ℕ) : Decidable (tgSW y) := by unfold tgSW; infer_instance

set_option maxRecDepth 100000 in
theorem tg_st0_wr_all : (wr (stageC 1440 .skip)).all (fun y => decide (tgSW y)) = true := by
  decide +kernel

theorem tg_stage_wr (oc : Cm) (y : ℕ) (h : y ∈ wr (stageC 1440 oc)) :
    tgSW y ∨ y ∈ wr oc := by
  have h0 : y ∈ wr (stageC 1440 .skip) → tgSW y := fun h' => by
    have := List.all_eq_true.mp tg_st0_wr_all y h'; simpa using this
  by_cases hy : y ∈ wr oc
  · exact .inr hy
  · left; apply h0
    simp only [stageC, stBody, wr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto

theorem tg_stage_sa (oc : Cm) (a : ℕ) (h : a ∈ sa (stageC 1440 oc)) : a ∈ sa (trialC 1440) ∨ a ∈ sa oc := by
  simp only [stageC, stBody, sa, List.mem_append, List.not_mem_nil, or_false, false_or] at h
  tauto

set_option maxRecDepth 100000 in
theorem tg_trial_sa_all : (sa (trialC 1440)).all (fun a => decide (a = 1440)) = true := by decide +kernel

theorem tg_trial_sa (a : ℕ) (h : a ∈ sa (trialC 1440)) : a = 1440 := by
  have := List.all_eq_true.mp tg_trial_sa_all a h; simpa using this

/-- The registers of `ChkI` other than the drawn residue `vaRo` and the scratch `dF`. -/
def tgCkR (y : ℕ) : Prop :=
  y = 700 ∨ y = 701 ∨ y = 702 ∨ y = 1009 ∨ y = 1122 ∨ y = 1102 ∨ y = 1106 ∨ y = 1202 ∨ y = 1204 ∨ y = 904 ∨
    y = 1218 ∨ y = 1219 ∨ y = 1205 ∨ y = 1206 ∨ y = 1208 ∨ y = 903 ∨ y = 907 ∨ y = 908 ∨ (510 ≤ y ∧ y ≤ 514)

/-- The arrays `ChkI` reads. -/
def tgCkA (a : ℕ) : Prop := a = 2 ∨ (4 ≤ a ∧ a ≤ 10)

section
variable {E : Env} {P : ℕ} [NeZero P] {q d s n : ℕ} {e : Fin n ≃ Co q d s} {F L : ℕ} {b : Co q d s → ZMod P}
  {N MM K Kb Lc CL CD : ℕ}

omit [NeZero P] in
theorem ChkI.tg {ρ : ZMod P} {σ τ : St} (H : ChkI E e F L b ρ tgA N MM K Kb Lc CL CD σ) (ρ' : ZMod P)
    (hr : ∀ y, tgCkR y → τ.reg y = σ.reg y) (ha : ∀ a, tgCkA a → τ.arr a = σ.arr a)
    (hro : τ.reg vaRo = ρ'.val) (hdf : τ.reg 902 < 2 ^ E.w) : ChkI E e F L b ρ' tgA N MM K Kb Lc CL CD τ where
  bb := fun x => by rw [show tgA.aB = 2 from rfl, ha 2 (by simp [tgCkA])]; exact H.bb x
  tF := fun i hi => by rw [show tgA.aF = 4 from rfl, ha 4 (by simp [tgCkA])]; exact H.tF i hi
  tG := fun i hi => by rw [show tgA.aG = 5 from rfl, ha 5 (by simp [tgCkA])]; exact H.tG i hi
  tD := fun i hi => by rw [show tgA.aD = 6 from rfl, ha 6 (by simp [tgCkA])]; exact H.tD i hi
  tA := fun i hi => by rw [show tgA.aA = 7 from rfl, ha 7 (by simp [tgCkA])]; exact H.tA i hi
  tE := fun i hi => by rw [show tgA.aE = 8 from rfl, ha 8 (by simp [tgCkA])]; exact H.tE i hi
  tab := fun m hm => by
    rw [show tgA.aRe = 9 from rfl, show tgA.aIm = 10 from rfl, ha 9 (by simp [tgCkA]), ha 10 (by simp [tgCkA])]
    exact H.tab m hm
  fix := H.fix.of (hr _ (by simp [tgCkR])) (hr _ (by simp [tgCkR])) (hr _ (by simp [tgCkR])) (hr _ (by simp [tgCkR]))
  xq := by rw [hr _ (by simp [tgCkR])]; exact H.xq
  xd := by rw [hr _ (by simp [tgCkR])]; exact H.xd
  xnn := by rw [hr _ (by simp [tgCkR])]; exact H.xnn
  xp := by rw [hr _ (by simp [tgCkR])]; exact H.xp
  xcl := by rw [hr _ (by simp [tgCkR])]; exact H.xcl
  xvn := by rw [hr _ (by simp [tgCkR])]; exact H.xvn
  xvr := hro
  xmr := by rw [hr _ (by simp [tgCkR])]; exact H.xmr
  xmk := by rw [hr _ (by simp [tgCkR])]; exact H.xmk
  xn := by rw [hr _ (by simp [tgCkR])]; exact H.xn
  xk := by rw [hr _ (by simp [tgCkR])]; exact H.xk
  xlc := by rw [hr _ (by simp [tgCkR])]; exact H.xlc
  xmm := by rw [hr _ (by simp [tgCkR])]; exact H.xmm
  xcd := by rw [hr _ (by simp [tgCkR])]; exact H.xcd
  nc := by rw [hr _ (by simp [tgCkR])]; exact H.nc
  nl := by rw [hr _ (by simp [tgCkR])]; exact H.nl
  np := by rw [hr _ (by simp [tgCkR])]; exact H.np
  br := by rw [hr _ (by simp [tgCkR])]; exact H.br
  pr := by rw [hr _ (by simp [tgCkR])]; exact H.pr
  kr := by rw [hr _ (by simp [tgCkR])]; exact H.kr
  df := hdf

end

theorem oKeep.tg {n : ℕ} {E : Env} {m h cap W : ℕ} {c : Fin n → ℤ} {P t T : ℤ} {σ τ : St}
    (H : oKeep E m h cap W c P t T σ) (t' T' : ℤ)
    (hr : ∀ y, (y = 1410 ∨ y = 1411 ∨ y = 1412 ∨ y = 1315) → τ.reg y = σ.reg y)
    (ha : ∀ a, (a = 1450 ∨ a = 1451 ∨ a = 1452) → τ.arr a = σ.arr a)
    (hT : τ.reg zqT = zenc E.w T') (ht : τ.reg zqt = zenc E.w t') : oKeep E m h cap W c P t' T' τ := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := H
  refine ⟨by rw [hr _ (by simp)]; exact k1, by rw [hr _ (by simp)]; exact k2, by rw [hr _ (by simp)]; exact k3,
    hT, ht, by rw [show afN = 1315 from rfl, hr _ (by simp)]; exact k6, fun i hi => ?_, fun i hi => ?_, fun k hk => ?_⟩
  · rw [ha _ (by simp)]; exact k7 i hi
  · rw [ha _ (by simp)]; exact k8 i hi
  · rw [ha _ (by simp)]; exact k9 k hk

end SS.Fast.Impl.HL
