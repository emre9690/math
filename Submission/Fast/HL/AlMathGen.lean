import Submission.Fast.HL.AlMathBlk
import Submission.Fast.HL.AlWt

/-!
# Models for the machine's list generation and pairing

* `wM_eq_wR`, `card_inter_eq_cR`: the machine's weight and level counts are `wM` and `|x ∩ M|`.
-/

open Finset

namespace SS.Fast

open SS.Fast.Impl.HL

section W
variable {n : ℕ}

theorem wM_eq_wR (F : Finset (Fin n)) (f : Fin n → ℤ) (x : ℕ) :
    wM F f x = wR (extF f) (finsetToMask F) x n := by
  unfold wM wR
  rw [← Fin.sum_univ_eq_sum_range (fun j => if x.testBit j then sgnN (finsetToMask F) (extF f) j else 0) n,
    ← sum_filter]
  refine sum_congr ?_ fun i _ => ?_
  · ext i; simp [maskToFinset]
  · unfold sgn sgnN extF
    have : (finsetToMask F).testBit i = true ↔ i ∈ F := by
      rw [testBit_finsetToMask]; simp only [mem_map, Fin.valEmbedding_apply]
      exact ⟨fun ⟨a, ha, e⟩ => by rwa [Fin.ext e] at ha, fun h => ⟨i, h, rfl⟩⟩
    by_cases hi : i ∈ F
    · simp [hi, this.mpr hi]
    · have : (finsetToMask F).testBit i = false := by
        cases h : (finsetToMask F).testBit i
        · rfl
        · exact absurd (this.mp h) hi
      simp [hi, this]

theorem card_inter_eq_cR (M : Finset (Fin n)) (x : ℕ) :
    (maskToFinset n x ∩ M).card = cR (finsetToMask M) x n := by
  unfold cR
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [mem_map, mem_inter, mem_maskToFinset, Fin.valEmbedding_apply, mem_filter, mem_range]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    refine ⟨i.2, h1, ?_⟩
    rw [testBit_finsetToMask]; exact mem_map_of_mem _ h2
  · rintro ⟨hj, h1, h2⟩
    refine ⟨⟨j, hj⟩, ⟨h1, ?_⟩, rfl⟩
    rw [testBit_finsetToMask] at h2
    obtain ⟨i, hi, e⟩ := mem_map.mp h2
    have : i = ⟨j, hj⟩ := Fin.ext e
    rwa [← this]

end W

end SS.Fast
