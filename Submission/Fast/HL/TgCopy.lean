import Submission.Fast.HL.TgBase

/-!
# The per-target routine: registers, and the copy of a stage's found masks

Registers 1700–1720 (`tgR` stage counter, `tgNn = n`, `tgL` accumulated length, `tgI` copy counter, the saved
checksum flag and accumulator, the yes bit, the result, the per-target inputs and the saved constants); arrays
1701 (accumulated masks), 1702, 1704, 1705 (the verdict's scratch).
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

scoped notation "tgR" => (1700 : ℕ)
scoped notation "tgNn" => (1701 : ℕ)
scoped notation "tgL" => (1702 : ℕ)
scoped notation "tgI" => (1703 : ℕ)
scoped notation "tgFl" => (1704 : ℕ)
scoped notation "tgA1" => (1705 : ℕ)
scoped notation "tgA2" => (1706 : ℕ)
scoped notation "tgY" => (1707 : ℕ)
scoped notation "tgO" => (1708 : ℕ)
scoped notation "tgTm" => (1709 : ℕ)
scoped notation "tgRo" => (1710 : ℕ)
scoped notation "tgt" => (1711 : ℕ)
scoped notation "svF" => (1712 : ℕ)
scoped notation "svQ" => (1713 : ℕ)
scoped notation "svL" => (1714 : ℕ)
scoped notation "svB" => (1715 : ℕ)
scoped notation "svN" => (1716 : ℕ)
scoped notation "svP" => (1717 : ℕ)
scoped notation "svn" => (1718 : ℕ)
scoped notation "svMk" => (1720 : ℕ)

/-- Append `aFnd[0 … asF)`, masked to `n` bits, to the accumulated list in array 1701. -/
def tgCp (aFnd : ℕ) : Cm :=
  .rep tgI asF (.sto 1701 (.bin .add (.r tgL) (.r tgI)) (.bin .and (.ld aFnd (.r tgI)) (.r svMk)))

theorem tg_foldl_snoc (g : ℕ → ℕ) (l : List ℕ) :
    ∀ k, (List.range k).foldl (fun a i => a ++ [g i]) l = l ++ (List.range k).map g
  | 0 => by simp
  | k + 1 => by rw [List.range_succ, List.foldl_append, tg_foldl_snoc g l k]; simp

section
variable {E : Env}

theorem tg_cp_den (aFnd n : ℕ) (σ : St) (Lj : List ℕ) (k : ℕ) (hne : aFnd ≠ 1701) (hL : ArrL 1701 Lj σ)
    (htl : σ.reg tgL = Lj.length) (hk : σ.reg asF = k) (hkw : Lj.length + k < 2 ^ E.w)
    (hMk : σ.reg svMk = 2 ^ n - 1) (hMw : 2 ^ n ≤ 2 ^ E.w)
    (hA1 : E.A * (Lj.length + k + 1) ≤ 2 ^ (E.w - 1)) (hA2 : E.A * (k + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E (tgCp aFnd) σ = (.ok τ, c) ∧ c ≤ k * 15 + 3 ∧
      ArrL 1701 (Lj ++ (List.range k).map fun i => σ.arr aFnd i &&& (2 ^ n - 1)) τ ∧
      (∀ y, y ≠ tgI → τ.reg y = σ.reg y) ∧ (∀ a, a ≠ 1701 → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  have hkw' : k < 2 ^ E.w := by omega
  have hMw' : 2 ^ n - 1 < 2 ^ E.w := by have := Nat.two_pow_pos n; omega
  set g : ℕ → ℕ := fun i => σ.arr aFnd i &&& (2 ^ n - 1) with hg
  let I : ℕ → St → Prop := fun i τ => ArrL 1701 (Lj ++ (List.range i).map g) τ ∧
    (∀ y, y ≠ tgI → τ.reg y = σ.reg y) ∧ (∀ a, a ≠ 1701 → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  have h0 : I 0 σ := ⟨by simpa using hL, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  obtain ⟨τ, c, hd, hc, he⟩ := rep_inv (E := E) (s := .sto 1701 (.bin .add (.r tgL) (.r tgI))
      (.bin .and (.ld aFnd (.r tgI)) (.r svMk))) (c := tgI) (n := asF) (σ := σ) (by rw [hk]; exact hkw') 12 I
      h0 (by
    intro i hi τ ⟨e1, e2, e3, e4⟩
    rw [hk] at hi
    have hiw : i < 2 ^ E.w := by omega
    have x_L : (τ.set tgI i).reg tgL = Lj.length := by simp [e2 tgL (by decide), htl]
    have x_M : (τ.set tgI i).reg svMk = 2 ^ n - 1 := by simp [e2 svMk (by decide), hMk]
    have x_I : (τ.set tgI i).reg tgI = i := by simp
    have x_F : (τ.set tgI i).arr aFnd i = σ.arr aFnd i := by simp [e3 aFnd hne]
    have hlen : (Lj ++ (List.range i).map g).length = Lj.length + i := by simp
    have hsum : (Lj.length + i) % 2 ^ E.w = Lj.length + i := Nat.mod_eq_of_lt (by omega)
    have hd1 : den E (.sto 1701 (.bin .add (.r tgL) (.r tgI)) (.bin .and (.ld aFnd (.r tgI)) (.r svMk)))
        (τ.set tgI i) = (.ok ((τ.set tgI i).setA 1701 (Lj.length + i) (g i)), 12) := by
      have hA' : E.A * (Lj.length + i + 1) ≤ 2 ^ (E.w - 1) :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) hA1
      have hA'' : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA2
      simp only [den, sf, ev, opv, x_L, x_M, x_I, Nat.mod_eq_of_lt (show Lj.length < 2 ^ E.w by omega),
        Nat.mod_eq_of_lt hiw, Nat.mod_eq_of_lt hMw', hsum, x_F, hA', hA'', decide_true, Bool.and_true, if_true]
      simp [ecost, hg]
    refine ⟨_, 12, hd1, le_refl _, ?_, ?_, ?_, ?_⟩
    · rw [List.range_succ, List.map_append, ← List.append_assoc]
      have := (e1.set tgI i).push (g i)
      rw [hlen] at this; simpa using this
    · intro y hy; simp only [St.setA_reg, St.set_reg, if_neg hy]; exact e2 y hy
    · intro a ha; funext j; simp only [St.setA_arr, St.set_arr]; rw [if_neg (by tauto)]; exact congrFun (e3 a ha) j
    · simp [e4])
  obtain ⟨e1, e2, e3, e4⟩ := he
  rw [hk] at hd hc e1
  refine ⟨τ.set tgI k, c, hd, by omega, e1.set _ _, fun y hy => by simp [hy, e2 y hy], fun a ha => by simp [e3 a ha],
    by simp [e4]⟩

end

end SS.Fast.Impl.HL
