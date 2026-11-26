import Submission.Fast.HL.Sort
import Submission.Fast.HL.KeysList

/-!
# Sorting the low keys

After `keysC` (no overflow), the scratch array holds `LKl` with its length in `oN`; `sortDD` then leaves in
`aLK` a strictly sorted list `LK` with the members of `LKl`, so `KeysOK (HKl) LK`; `LKl` has no repeats, so
`LK.length = nLo`.
-/

open Finset SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

open ProdM KeysM

set_option linter.unusedSectionVars false

variable {P : ℕ} [NeZero P] {q d s : ℕ}

section
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)

theorem LKl_nodup : (LKl b ω pt).Nodup := by
  unfold LKl
  rw [List.nodup_flatMap]
  have hB : 0 < Bz s pt := Nat.one_le_two_pow
  have hmod : ∀ l < Bz s pt, ∀ x ∈ KeysM.blk q (Rmax d) l (Bz s pt) (loL b ω pt l), x % Bz s pt = l := by
    intro l hl x hx
    simp only [KeysM.blk, List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
  refine ⟨fun l hl => ?_, ?_⟩
  · have hs := pk_sorted (Rmax d) q (loL b ω pt l) (loL_ok b ω pt l)
    simp only [KeysM.blk]
    refine List.Nodup.map (fun x y h => ?_) hs.nodup
    have : Bz s pt * x = Bz s pt * y := by omega
    exact Nat.eq_of_mul_eq_mul_left hB this
  · refine List.Pairwise.imp_of_mem (fun {a c} ha hc hac => ?_) List.nodup_range
    rw [List.mem_range] at ha hc
    intro x hxa hxc
    exact hac ((hmod a ha x hxa).symm.trans (hmod c hc x hxc))

end

section
variable {E : Env}

/-- **Sorting the low keys.** -/
theorem keysSort_den (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (aSc aLK : ℕ) (σ : St) (hab : aSc ≠ aLK) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (4 * nLo b ω pt + 4) ≤ 2 ^ (E.w - 1)) (hla : ArrL aSc (LKl b ω pt) σ)
    (hN : σ.reg oN = nLo b ω pt) :
    ∃ τ c, den E (sortDD aSc aLK) σ = (.ok τ, c) ∧
      c ≤ 350 * (nLo b ω pt * (Nat.log 2 (nLo b ω pt) + 1) + 1) ∧
      (∃ LK, ArrL aLK LK τ ∧ τ.reg oL = LK.length ∧ LK.length = nLo b ω pt ∧
        KeysOK b φ ω pt (HKl b φ ω pt) LK) ∧
      (∀ y, (y < oW ∨ oL < y) → τ.reg y = σ.reg y) ∧
      (∀ c, c ≠ aSc → c ≠ aLK → τ.arr c = σ.arr c) ∧ τ.pos = σ.pos := by
  have hl := length_LKl b ω pt
  obtain ⟨τ, c, hd, hc, ⟨L', hb, hL, hs, hm⟩, hr, ha, hp⟩ := sortDD_den (E := E) aSc aLK (LKl b ω pt) σ hab hA hw
    (by rw [hl]; exact hNw) hla (by rw [hN, hl])
  rw [hl] at hc
  have hlen : L'.length = nLo b ω pt := by
    rw [← hl]
    exact ((List.perm_ext_iff_of_nodup hs.nodup (LKl_nodup b ω pt)).2 hm).length_eq
  exact ⟨τ, c, hd, hc, ⟨L', hb, hL, hlen, keysOK b φ ω pt L' hs hm⟩, hr, ha, hp⟩

end

end SS.Fast.Impl.HL
