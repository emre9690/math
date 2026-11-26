import Submission.Fast.HL.ChkTop
import Submission.Fast.HL.DecMath
import Submission.Fast.HL.Fix
import Submission.Fast.Assembly.ChkBound

/-!
# The checksum output sum is small (`v_Z`)

A successful checksum run returns `z = scl n P · toC F (outSum …)`; `toC F` is injective and `scl n P ≠ 0`, so any
`Z` with `z = scl n P · toC F Z` is that sum.  Each pattern contributes at most `(N+1)·Mx·2^(F+1)` per coordinate
(`|pJ| ≤ 2^(F+1)` by `jcA_take_bd`, divisions shrink, at most `Mx` matches), so `sz_vZ` gives the `v_Z` field
from the word-size hypothesis `hZw`.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-- Both coordinates are at most `X` in absolute value. -/
def szB (z : ℤ × ℤ) (X : ℤ) : Prop := |z.1| ≤ X ∧ |z.2| ≤ X

theorem szB_zero (X : ℤ) (hX : 0 ≤ X) : szB 0 X := by simp [szB, hX]

theorem szB_mono {z : ℤ × ℤ} {X Y : ℤ} (h : szB z X) (hXY : X ≤ Y) : szB z Y := ⟨h.1.trans hXY, h.2.trans hXY⟩

theorem szB_dvZ {z : ℤ × ℤ} {X : ℤ} (h : szB z X) (m : ℕ) : szB (dvZ z m) X :=
  ⟨(Int.abs_ediv_le_abs _ _).trans h.1, (Int.abs_ediv_le_abs _ _).trans h.2⟩

theorem szB_smulZ {z : ℤ × ℤ} {X : ℤ} (h : szB z X) (c : ℕ) : szB (smulZ c z) (c * X) := by
  unfold smulZ szB
  refine ⟨?_, ?_⟩ <;> simp only [abs_mul, Nat.abs_cast] <;>
    exact mul_le_mul_of_nonneg_left (by first | exact h.1 | exact h.2) (by positivity)

theorem szB_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) (X : ℤ) (h : ∀ i ∈ s, szB (f i) X) :
    szB (∑ i ∈ s, f i) (s.card * X) := by
  unfold szB
  refine ⟨?_, ?_⟩
  · rw [Prod.fst_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have := sum_le_sum fun i hi => (h i hi).1
    simpa [sum_const, nsmul_eq_mul] using this
  · rw [Prod.snd_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have := sum_le_sum fun i hi => (h i hi).2
    simpa [sum_const, nsmul_eq_mul] using this

theorem sz_clist_len {P q d s n : ℕ} [NeZero P] (e : Fin n ≃ Co q d s) (b φ : Co q d s → ZMod P) :
    (clist e b φ).length = n := by simp [clist]

theorem sz_pJ {P q d s n : ℕ} [NeZero P] (e : Fin n ≃ Co q d s) (F L : ℕ) (b φ : Co q d s → ZMod P) (ρ : ZMod P)
    (k : ℕ) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1) :
    szB (pJ e F L b φ ρ k) (2 ^ (F + 1)) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have := jcA_take_bd F L P ρ.val k hP hF hL (clist e b φ) (by rw [sz_clist_len]; exact hD) (clist e b φ).length
  rw [List.take_length] at this
  exact this

open Classical in
theorem sz_Mc_le {P q d s : ℕ} (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) :
    Mc b φ ω pt ≤ (∏ j, Rz s pt j) * (Hc P (Bz s pt) * Bz s pt) := by
  unfold Mc
  rw [Fintype.card_subtype]
  have h1 : (univ.filter fun m : MC (P := P) (s := s) pt => MP b φ ω pt m).card ≤
      ((univ.filter fun r : Fin q → Fin (Rmax d) => ∀ j, (r j).val < Rz s pt j) ×ˢ
        (univ : Finset (Fin (Hc P (Bz s pt)) × Fin (Bz s pt)))).card := by
    refine card_le_card fun m hm => ?_
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hm ⊢
    exact fun j => (hm j).1
  refine h1.trans ?_
  rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine Nat.mul_le_mul_right _ ?_
  rw [Checksum.card_pi_filter (fun j (a : Fin (Rmax d)) => a.val < Rz s pt j)]
  refine prod_le_prod' fun j _ => ?_
  calc (univ.filter fun a : Fin (Rmax d) => a.val < Rz s pt j).card
      ≤ ((range (Rz s pt j)).attach).card := by
        rw [card_attach]
        calc _ = ((univ.filter fun a : Fin (Rmax d) => a.val < Rz s pt j).map ⟨Fin.val, Fin.val_injective⟩).card :=
              (card_map _).symm
          _ ≤ (range (Rz s pt j)).card := card_le_card fun x hx => by
              simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
              obtain ⟨a, ha, rfl⟩ := hx; exact mem_range.mpr ha
    _ = Rz s pt j := by rw [card_attach, card_range]

section
open Classical
variable {P q d s n : ℕ} [NeZero P] (e : Fin n ≃ Co q d s) (F L N MM : ℕ)
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P)

theorem sz_outPt (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1) (Mx : ℕ)
    (hMx : ∀ pt : Pat q d, Checksum.Valid pt → TabOK pt → (∏ j, Rz s pt j) * (Hc P (Bz s pt) * Bz s pt) ≤ Mx)
    (pt : Pat q d) (u : Fin N → Fin MM) :
    szB (outPt e F L N MM b φ ω ρ pt u) ((N + 1) * Mx * 2 ^ (F + 1)) := by
  have hY := fun k => sz_pJ e F L b φ ρ k hF hL hD
  have h0 : (0 : ℤ) ≤ (N + 1) * Mx * 2 ^ (F + 1) := by positivity
  unfold outPt
  split_ifs with h1 h2
  · obtain ⟨hv, ht, -, -⟩ := h1
    have hM : (Mc b φ ω pt : ℤ) ≤ Mx := by exact_mod_cast (sz_Mc_le b φ ω pt).trans (hMx pt hv ht)
    refine szB_dvZ (szB_mono (szB_sum univ _ ((Mc b φ ω pt : ℤ) * 2 ^ (F + 1)) fun t _ => ?_) ?_) N
    · split_ifs
      · unfold vS
        split
        · exact szB_zero _ (by positivity)
        · rename_i k _
          exact szB_dvZ (szB_smulZ (hY k.val) (Mc b φ ω pt)) _
      · exact szB_zero _ (by positivity)
    simp only [card_univ, Fintype.card_fin]
    have : (Mc b φ ω pt : ℤ) * 2 ^ (F + 1) ≤ Mx * 2 ^ (F + 1) := mul_le_mul_of_nonneg_right hM (by positivity)
    nlinarith [show (0 : ℤ) ≤ 2 ^ (F + 1) by positivity, show (0 : ℤ) ≤ (N : ℤ) by positivity]
  · obtain ⟨hv, ht⟩ := h2
    have hM : (Mc b φ ω pt : ℤ) ≤ Mx := by exact_mod_cast (sz_Mc_le b φ ω pt).trans (hMx pt hv ht)
    refine szB_mono (szB_sum univ _ (2 ^ (F + 1)) fun m _ => ?_) ?_
    · unfold vD
      split
      · exact szB_zero _ (by positivity)
      · exact szB_dvZ (hY _) _
    rw [card_univ]
    have e1 : (Fintype.card (Mt b φ ω pt) : ℤ) = Mc b φ ω pt := rfl
    rw [e1]
    have : (Mc b φ ω pt : ℤ) * 2 ^ (F + 1) ≤ Mx * 2 ^ (F + 1) := mul_le_mul_of_nonneg_right hM (by positivity)
    nlinarith [show (0 : ℤ) ≤ 2 ^ (F + 1) by positivity, show (0 : ℤ) ≤ (N : ℤ) * Mx by positivity]
  · exact szB_zero _ h0

theorem sz_outSum (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1) (Mx : ℕ)
    (hMx : ∀ pt : Pat q d, Checksum.Valid pt → TabOK pt → (∏ j, Rz s pt j) * (Hc P (Bz s pt) * Bz s pt) ≤ Mx)
    (idx : Pat q d × Fin N → Fin MM) :
    szB (outSum e F L N MM b φ ω ρ idx) (Fintype.card (Pat q d) * ((N + 1) * Mx * 2 ^ (F + 1))) := by
  unfold outSum
  have := szB_sum (univ : Finset (Pat q d)) (fun pt => outPt e F L N MM b φ ω ρ pt (fun t => idx (pt, t))) _
    fun pt _ => sz_outPt e F L N MM b φ ω ρ hF hL hD Mx hMx pt (fun t => idx (pt, t))
  simpa [card_univ] using this

end

theorem sz_toC_inj (F : ℕ) {Z Z' : ℤ × ℤ} (h : toC F Z = toC F Z') : Z = Z' := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [toC] at h1 h2
  have hp : (2 : ℝ) ^ F ≠ 0 := by positivity
  rw [div_left_inj' hp] at h1 h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem sz_scl_ne (n P : ℕ) [NeZero P] : scl n P ≠ 0 := by
  unfold scl
  have : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) this

theorem sz_runP_obind {w : ℕ} {α β : Type} (ρ : ℕ → BitVec w) (p : Prog (BitVec w) (Option α))
    (k : α → Prog (BitVec w) (Option β)) (r : ℕ) (y : β) (h : (runP (obind p k) ρ r).1 = some y) :
    ∃ x r', (runP (k x) ρ r').1 = some y := by
  rw [runP_obind] at h
  rcases hp : runP p ρ r with ⟨_ | x, r'⟩ <;> rw [hp] at h
  · cases h
  · exact ⟨x, r', h⟩

/-- **`v_Z` of `TgtPre`/`SuNP`.** -/
theorem sz_vZ (E : Env) {P q d s n : ℕ} [NeZero P] (e : Fin n ≃ Co q d s) (F L N MM K CL CD Fmax Mx : ℕ)
    (c : Fin n → ℤ) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1)
    (hMx : ∀ pt : Pat q d, Checksum.Valid pt → TabOK pt → (∏ j, Rz s pt j) * (Hc P (Bz s pt) * Bz s pt) ≤ Mx)
    (hZw : (2 * (Fintype.card (Pat q d) * ((N + 1) * Mx * 2 ^ (F + 1))) + n * Fmax + 1) *
      2 ^ (n + dcF (n * Fmax) + 2) < 2 ^ (E.w - 2)) :
    ∀ (ρ' : ZMod P) (ρw' : ℕ → BitVec E.w) (p : ℕ) (φ : Co q d s → ZMod P) (z : ℂ),
      (runP (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ' c)) ρw' p).1 = some (φ, z) →
      ∀ Z : ℤ × ℤ, z = scl n P * toC F Z →
        (|Z.1| + |Z.2| + ((n * Fmax : ℕ) : ℤ) + 1) * 2 ^ (n + dcF (n * Fmax) + 2) < 2 ^ (E.w - 2) := by
  intro ρ' ρw' p φ z hrun Z hZ
  unfold chkRun chkProg at hrun
  obtain ⟨φ', r1, h1⟩ := sz_runP_obind _ _ _ _ _ hrun
  obtain ⟨ω, r2, h2⟩ := sz_runP_obind _ _ _ _ _ h1
  obtain ⟨idx, r3, h3⟩ := sz_runP_obind _ _ _ _ _ h2
  simp only [runP_ret, outF, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨-, hz⟩ := h3
  have hZe : Z = outSum e F L N MM (bCo e c) φ' ω ρ' idx := by
    rw [hZ] at hz
    exact sz_toC_inj F (mul_left_cancel₀ (sz_scl_ne n P) hz).symm
  have hb := sz_outSum e F L N MM (bCo e c) φ' ω ρ' hF hL hD Mx hMx idx
  rw [← hZe] at hb
  have hc : (2 * (Fintype.card (Pat q d) * ((N + 1) * Mx * 2 ^ (F + 1))) + n * Fmax + 1 : ℕ) *
      2 ^ (n + dcF (n * Fmax) + 2) < (2 : ℤ) ^ (E.w - 2) := by exact_mod_cast hZw
  refine lt_of_le_of_lt ?_ hc
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  push_cast
  linarith [hb.1, hb.2]

end SS.Fast.Impl.HL
