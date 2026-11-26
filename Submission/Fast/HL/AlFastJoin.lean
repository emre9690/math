import Submission.Fast.HL.AlFastSideC

/-!
# Fast alias output: what one side computes

The join loop's list `EXL … |V|` is `sideL`, hence a permutation of `joinL U V (rz = rq)`, and its weight lists
are the images of the joined masks.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

theorem keyL_congr (Q : ℕ) (kv kv' : ℕ → ℕ) (N : ℕ) (h : ∀ j < N, kv j = kv' j) : keyL Q kv N = keyL Q kv' N := by
  unfold keyL; apply List.map_congr_left; intro j hj; rw [h j (List.mem_range.mp hj)]

theorem joinL_congr (U V : List ℕ) (q q' : ℕ → ℕ → Bool) (h : ∀ u ∈ U, ∀ v ∈ V, q u v = q' u v) :
    joinL U V q = joinL U V q' := by
  unfold joinL; apply List.flatMap_congr; intro v hv
  congr 1; apply List.filter_congr; intro u hu; exact h u hu v hv

theorem blq_eq (S : List ℕ) (hs : S.Pairwise (· ≤ ·)) (Q r : ℕ) :
    blq S Q r = S.filter fun x => decide (r * Q ≤ x) && decide (x < (r + 1) * Q) := blk_pos S hs _ _

theorem mem_blq (S : List ℕ) (Q r x : ℕ) (hx : x ∈ blq S Q r) : x ∈ S :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem flatMap_range_gD (V : List ℕ) (g : ℕ → List ℕ) :
    (List.range V.length).flatMap (fun t => g (gD V t)) = V.flatMap g := by
  conv_rhs => rw [← map_gD_range V]
  rw [List.flatMap_map]

theorem EXL_eq_sideL (S U V VB : List ℕ) (Q w ρ p off : ℕ) (f : ℕ → ℕ) (hs : S.Pairwise (· ≤ ·))
    (hVB : VB = V.map f) :
    EXL S U V VB Q w ρ p off V.length = sideL U V S Q (fun v => rqF w ρ p off (f v)) := by
  unfold EXL sideL
  rw [← flatMap_range_gD V (fun v => (blkI S Q (rqF w ρ p off (f v)) (rqF w ρ p off (f v) + 1)).map
    fun i => gD U i ||| v)]
  apply List.flatMap_congr; intro t ht
  have ht' := List.mem_range.mp ht
  have e : gD VB t = f (gD V t) := by
    subst hVB; rw [gD_eq _ _ (by simpa using ht'), gD_eq _ _ ht']; simp
  rw [e, blq_eq S hs, emX, blkI, List.map_map]; rfl

theorem EVL_eq_map (S U UB V VB VW : List ℕ) (Q w ρ p off : ℕ) (fu fv g : ℕ → ℕ)
    (hSk : ∀ x ∈ S, x % Q < U.length) (hUB : UB = U.map fu) (hVW : VW = V.map fv)
    (hadd : ∀ u ∈ U, ∀ v ∈ V, (fu u + fv v) % 2 ^ w = g (u ||| v)) :
    ∀ t ≤ V.length, EVL S UB VB VW Q w ρ p off t = (EXL S U V VB Q w ρ p off t).map g
  | 0, _ => by simp [EVL, EXL]
  | t + 1, ht => by
    rw [EVL_succ, EXL_succ, List.map_append, EVL_eq_map S U UB V VB VW Q w ρ p off fu fv g hSk hUB hVW hadd t
      (by omega)]
    congr 1
    unfold emV emX; rw [List.map_map]
    apply List.map_congr_left; intro x hx
    have hxS := mem_blq S Q _ x hx
    have hi := hSk x hxS
    have htV : t < V.length := by omega
    simp only [Function.comp]
    rw [hUB, hVW, gD_eq _ _ (by simpa using hi), gD_eq _ _ (by simpa using htV), gD_eq _ _ hi, gD_eq _ _ htV]
    simp only [List.getElem_map]
    exact hadd _ (List.getElem_mem _) _ (List.getElem_mem _)


theorem zoff_eq (w W p : ℕ) (a : ℤ) (hp : 0 < p) (ha : |a| ≤ W) (hW : (p + 1) * W < 2 ^ w) :
    (zenc w a + p * W) % 2 ^ w = zenc w (a + (p * W : ℕ)) := by
  have hpW : p * W < 2 ^ w := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ p)) hW
  have := zenc_add w a ((p * W : ℕ) : ℤ)
  rw [zenc_natCast w _ hpW] at this
  rw [← this]; rfl

theorem rz_val (w W p : ℕ) (a : ℤ) (hp : 0 < p) (ha : |a| ≤ W) (hW : (p + 1) * W < 2 ^ w) :
    ((rzF w p (p * W) (zenc w a) : ℕ) : ℤ) = a % (p : ℤ) := by
  unfold rzF
  rw [zoff_eq w W p a hp ha hW, Int.natCast_mod, (res_val w a W p hp ha hW).1, Int.add_mul_emod_self_left]

theorem rq_val (w W p ρ : ℕ) (b : ℤ) (hp : 0 < p) (hρ : ρ < p) (hb : |b| ≤ W) (hW : (p + 1) * W < 2 ^ w) :
    ((rqF w ρ p (p * W) (zenc w b) : ℕ) : ℤ) = ((ρ : ℤ) - b) % (p : ℤ) := by
  have h := rz_val w W p b hp hb hW
  unfold rzF at h
  unfold rqF
  have hlt : (zenc w b + p * W) % 2 ^ w % p < p := Nat.mod_lt _ hp
  rw [Int.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, h]
  have e : (ρ : ℤ) + p - b % p = (ρ - b) + p * (1 + b / p) := by
    have := Int.emod_add_mul_ediv b p; linarith
  rw [e, Int.add_mul_emod_self_left]

theorem rz_rq_iff (w W p ρ : ℕ) (a b : ℤ) (hp : 0 < p) (hρ : ρ < p) (ha : |a| ≤ W) (hb : |b| ≤ W)
    (hW : (p + 1) * W < 2 ^ w) :
    rzF w p (p * W) (zenc w a) = rqF w ρ p (p * W) (zenc w b) ↔ a % (p : ℤ) = ((ρ : ℤ) - b) % (p : ℤ) := by
  rw [← rz_val w W p a hp ha hW, ← rq_val w W p ρ b hp hρ hb hW]; exact_mod_cast Iff.rfl


theorem tb_M {n : ℕ} (M : Finset (Fin n)) (i : Fin n) : (finsetToMask M).testBit i = true ↔ i ∈ M := by
  rw [← mem_maskToFinset, maskToFinset_finsetToMask]

theorem gsetA_disj {n : ℕ} (M : Finset (Fin n)) (a1 b1 : ℕ) : Disjoint (gset n (lsA (finsetToMask M) a1 b1 n)) M := by
  rw [Finset.disjoint_left]; intro i hi hM
  simp only [gset, mem_filter, mem_univ, true_and, mem_lsA] at hi
  rw [← tb_M] at hM; rw [hM] at hi; simp at hi

theorem M_sub_gsetB {n : ℕ} (M : Finset (Fin n)) (b1 b2 : ℕ) : M ⊆ gset n (lsB (finsetToMask M) b1 b2 n) := by
  intro i hi; simp only [gset, mem_filter, mem_univ, true_and, mem_lsB]; exact ⟨i.isLt, Or.inl ((tb_M M i).mpr hi)⟩

section
variable {n : ℕ} (c : Fin n → ℤ) (P : ℤ) (F M : Finset (Fin n))

theorem memU (a1 b1 : ℕ) (u : ℕ) :
    u ∈ enL1 (extF (bred c P)) (finsetToMask F) (finsetToMask M) n 0 (lsA (finsetToMask M) a1 b1 n) ↔
      u < 2 ^ n ∧ maskToFinset n u ⊆ gset n (lsA (finsetToMask M) a1 b1 n) := by
  unfold enL1
  rw [List.mem_filter, mem_subsL _ (lsA_lt _ _ _ _), enP, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    cR_eq]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_, by simp⟩
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
    exact disjoint_of_subset_left h.2 (gsetA_disj M a1 b1)

theorem memV (b1 b2 lev : ℕ) (v : ℕ) :
    v ∈ enL1 (extF (bred c P)) (finsetToMask F) (finsetToMask M) n lev (lsB (finsetToMask M) b1 b2 n) ↔
      v < 2 ^ n ∧ maskToFinset n v ⊆ (gset n (lsB (finsetToMask M) b1 b2 n) \ M) ∪ M ∧
        (maskToFinset n v ∩ M).card = lev := by
  unfold enL1
  rw [List.mem_filter, mem_subsL _ (lsB_lt _ _ _ _), enP, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    cR_eq, Finset.sdiff_union_of_subset (M_sub_gsetB M b1 b2)]
  constructor
  · exact fun h => ⟨h.1.1, h.1.2, h.2.1⟩
  · exact fun h => ⟨⟨h.1, h.2.1⟩, h.2.2, by simp⟩


theorem disjAB (a1 b1 b2 : ℕ) : Disjoint (gset n (lsA (finsetToMask M) a1 b1 n))
    (gset n (lsB (finsetToMask M) b1 b2 n) \ M) := by
  rw [Finset.disjoint_left]; intro i hi hj
  simp only [gset, mem_filter, mem_univ, true_and, mem_lsA] at hi
  simp only [mem_sdiff, gset, mem_filter, mem_univ, true_and, mem_lsB] at hj
  obtain ⟨⟨-, h1⟩, h2⟩ := hj
  rw [← tb_M] at h2
  rcases h1 with h1 | h1
  · exact h2 h1
  · omega

/-- What one side computes, in terms of masks. -/
theorem sideM (w a1 b1 b2 lev ρ p W : ℕ) (hp : 0 < p) (hρ : ρ < p)
    (hWa : ∀ x, |wR (extF (bred c P)) (finsetToMask F) x n| ≤ W) (hW : (p + 1) * W < 2 ^ w) (S : List ℕ)
    (hSs : S.Pairwise (· < ·)) :
    let U := enL1 (extF (bred c P)) (finsetToMask F) (finsetToMask M) n 0 (lsA (finsetToMask M) a1 b1 n)
    let V := enL1 (extF (bred c P)) (finsetToMask F) (finsetToMask M) n lev (lsB (finsetToMask M) b1 b2 n)
    let fb := fun x => zenc w (wR (extF (bred c P)) (finsetToMask F) x n)
    let fc := fun x => zenc w (wR (extF c) (finsetToMask F) x n)
    (∀ x, x ∈ S ↔ x ∈ keyL U.length (fun j => rzF w p (p * W) (gD (U.map fb) j)) U.length) →
    (∀ x, x ∈ EXL S U V (V.map fb) U.length w ρ p (p * W) V.length ↔
      x ∈ maskL c P F (gset n (lsA (finsetToMask M) a1 b1 n) ∪ (gset n (lsB (finsetToMask M) b1 b2 n) \ M)) M lev p
        (ρ : ℤ)) ∧
    (EXL S U V (V.map fb) U.length w ρ p (p * W) V.length).Nodup ∧
    EVL S (U.map fb) (V.map fb) (V.map fb) U.length w ρ p (p * W) V.length =
      (EXL S U V (V.map fb) U.length w ρ p (p * W) V.length).map fb ∧
    EVL S (U.map fc) (V.map fb) (V.map fc) U.length w ρ p (p * W) V.length =
      (EXL S U V (V.map fb) U.length w ρ p (p * W) V.length).map fc := by
  intro U V fb fc hSm
  have hSnd : S.Nodup := hSs.imp (fun h => Nat.ne_of_lt h)
  have hU := memU c P F M a1 b1
  have hV := memV c P F M b1 b2 lev
  have h1M := gsetA_disj M a1 b1
  have h12 := disjAB M a1 b1 b2
  have h2M : Disjoint (gset n (lsB (finsetToMask M) b1 b2 n) \ M) M := sdiff_disjoint
  have hJ := EXL_eq_sideL S U V (V.map fb) U.length w ρ p (p * W) fb (hSs.imp le_of_lt) rfl
  have hm' : ∀ x, x ∈ S ↔ x ∈ keyL U.length (fun j => rzF w p (p * W) (fb (gD U j))) U.length := by
    intro x; rw [hSm x, keyL_congr]; intro j hj
    rw [gD_eq _ _ (by simpa using hj), gD_eq _ _ hj]; simp
  have hperm := sideL_perm U V S U.length (fun u => rzF w p (p * W) (fb u)) (fun v => rqF w ρ p (p * W) (fb v))
    hSnd hm' le_rfl
  have hq : joinL U V (fun u v => decide (rzF w p (p * W) (fb u) = rqF w ρ p (p * W) (fb v))) =
      joinL U V (qRes c P F p (ρ : ℤ)) := by
    apply joinL_congr; intro u _ v _
    unfold qRes; simp only [fb]
    rw [wM_eq_wR, wM_eq_wR]
    exact decide_eq_decide.mpr (rz_rq_iff w W p ρ _ _ hp hρ (hWa u) (hWa v) hW)
  rw [hq] at hperm
  have hρ' : (ρ : ℤ) % (p : ℤ) = ρ := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hρ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; rw [hJ, hperm.mem_iff]; exact mem_joinL_maskL c P F h12 h1M h2M lev p (ρ : ℤ) hρ' U V hU hV x
  · rw [hJ]
    refine hperm.nodup_iff.mpr (nodup_joinL (A := gset n (lsA (finsetToMask M) a1 b1 n))
        (B := (gset n (lsB (finsetToMask M) b1 b2 n) \ M) ∪ M) (disjoint_union_right.mpr ⟨h12, h1M⟩) U V _
        (enum_nodup (n := n) _ (lsA_lt _ _ _ _) (lsA_nodup _ _ _ _) _)
        (enum_nodup (n := n) _ (lsB_lt _ _ _ _) (lsB_nodup _ _ _ _) _)
        (fun u hu => (hU u).mp hu) (fun v hv => ⟨((hV v).mp hv).1, ((hV v).mp hv).2.1⟩))
  all_goals
    have hSk : ∀ x ∈ S, x % U.length < U.length := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_keyL_lt _ _ _ x ((hSm x).mp hx); rw [key_mod _ _ _ hj]; exact hj
    have hdj : ∀ u ∈ U, ∀ v ∈ V, Disjoint (maskToFinset n u) (maskToFinset n v) := fun u hu v hv =>
      disjoint_of_subset_left ((hU u).mp hu).2 (disjoint_of_subset_right ((hV v).mp hv).2.1
        (disjoint_union_right.mpr ⟨h12, h1M⟩))
    refine EVL_eq_map S U _ V _ _ U.length w ρ p (p * W) _ _ _ hSk rfl rfl (fun u hu v hv => ?_) V.length le_rfl
    simp only [fb, fc]
    rw [← wM_eq_wR, ← wM_eq_wR, ← wM_eq_wR, wM_or F _ u v (hdj u hu v hv), ← zenc_add]; rfl

end
end SS.Fast.Impl.HL
