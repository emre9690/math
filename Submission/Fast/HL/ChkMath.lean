import Submission.Fast.HL.ChkSum
import Submission.Fast.HL.OutBridge

/-!
# Arithmetic facts for the checksum pattern step

Magnitude of one match value, of a value sum, a list sum as a range sum, monotonicity of `bitsFor`.
-/

open Finset SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

theorem bitsFor_mono {a b : ℕ} (h : a ≤ b) : bitsFor a ≤ bitsFor b := by
  unfold bitsFor
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have := Nat.log_mono_right (b := 2) (show a - 1 ≤ b - 1 by omega)
  omega

theorem sum_map_range (AK : List ℕ) (f : ℕ → ℤ × ℤ) :
    (AK.map f).sum = ∑ t ∈ range AK.length, f (AK.getD t 0) := by
  induction AK using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.map_append, List.sum_append, ih, List.length_append, List.length_singleton,
      Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [List.getD_append _ _ _ _ ht]
    · rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp

section
variable {P : ℕ} [NeZero P] {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b φ : Co q d s → ZMod P)
  (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)

theorem vX_bd (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1) (c x : ℕ) :
    |(OM.vX e F L b φ ω ρ pt c x).1| ≤ c * 2 ^ (F + 1) ∧ |(OM.vX e F L b φ ω ρ pt c x).2| ≤ c * 2 ^ (F + 1) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hlen := clist_length e b φ
  have hb := jcA_take_bd F L P ρ.val (OM.keyOf (Bz s pt) (Rmax d ^ q) x) hP hF hL (clist e b φ)
    (by rw [hlen]; exact hD) (clist e b φ).length
  rw [List.take_length] at hb
  have hc0 : (0 : ℤ) ≤ c := by positivity
  unfold OM.vX
  split_ifs
  · simp only [dvZ, smulZ]
    refine ⟨le_trans (Int.abs_ediv_le_abs _ _) ?_, le_trans (Int.abs_ediv_le_abs _ _) ?_⟩
    · rw [abs_mul, abs_of_nonneg hc0]; push_cast
      exact mul_le_mul_of_nonneg_left (by unfold pJ; exact_mod_cast hb.1) hc0
    · rw [abs_mul, abs_of_nonneg hc0]; push_cast
      exact mul_le_mul_of_nonneg_left (by unfold pJ; exact_mod_cast hb.2) hc0
  · simp only [Prod.fst_zero, Prod.snd_zero, abs_zero]; constructor <;> positivity

theorem vSum_bd (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1) (AK : List ℕ) (c : ℕ) (ix : ℕ → ℕ)
    (k : ℕ) :
    |(vSum e F L b φ ω ρ pt AK c ix k).1| ≤ k * (c * 2 ^ (F + 1)) ∧
      |(vSum e F L b φ ω ρ pt AK c ix k).2| ≤ k * (c * 2 ^ (F + 1)) := by
  induction k with
  | zero => simp [vSum]
  | succ k ih =>
    have h := vX_bd e F L b φ ω ρ pt hF hL hD c (AK.getD (ix k) 0)
    unfold vSum at ih ⊢
    rw [Finset.sum_range_succ, Prod.fst_add, Prod.snd_add]
    push_cast
    constructor
    · refine le_trans (abs_add_le _ _) ?_; push_cast at ih h; nlinarith [ih.1, h.1]
    · refine le_trans (abs_add_le _ _) ?_; push_cast at ih h; nlinarith [ih.2, h.2]

end

end SS.Fast.Impl.HL
