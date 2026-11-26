import Submission.Fast.HL.OutModel

/-!
# The machine's per-pattern output equals `outPt`

`outPt_eq`: with correct key lists, `Det.outPt` is `outL` over the match-key list `allK`.
`mu_pos_of_mem`: a match key with a valid frequency has positive multiplicity.
`allK_lookup`: the `t`-th match key from prefix sums of group sizes (as a lower-bound search finds the block)
and a lower-bound search in the low keys. `grp_length`, `preLen_grps`: group sizes and their prefix sums.
-/

open Finset SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL.OM

variable {P : ℕ} [NeZero P] {q d s : ℕ}

set_option linter.unusedSectionVars false

/-! ## Reading a key -/

theorem ordM_div (pt : Pat q d) (m : MC (P := P) (s := s) pt) :
    ordM pt m / (Rmax d ^ q * Bz s pt) = m.2.1.val := by
  have hB := Bz_pos (s := s) pt
  have hr := rcode_lt m.1
  have hl := m.2.2.isLt
  unfold ordM
  apply Nat.div_eq_of_lt_le
  · nlinarith
  · have : rcode m.1 * Bz s pt + m.2.2.val < Rmax d ^ q * Bz s pt := by
      have : (rcode m.1 + 1) * Bz s pt ≤ Rmax d ^ q * Bz s pt := Nat.mul_le_mul_right _ hr
      nlinarith
    nlinarith

theorem ordM_mod (pt : Pat q d) (m : MC (P := P) (s := s) pt) : ordM pt m % Bz s pt = m.2.2.val := by
  unfold ordM
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.2.2.isLt]

theorem keyOf_ordM (pt : Pat q d) (m : MC (P := P) (s := s) pt) :
    keyOf (Bz s pt) (Rmax d ^ q) (ordM pt m) = m.2.1.val * Bz s pt + m.2.2.val := by
  unfold keyOf; rw [ordM_div, ordM_mod]

section
variable {n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ)
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)

theorem smulZ_one (z : ℤ × ℤ) : smulZ 1 z = z := by simp [smulZ]

open Classical in
/-- A match's value scaled by `c`, through its key. -/
theorem vX_ordM (c : ℕ) (m : Mt b φ ω pt) :
    vX e F L b φ ω ρ pt c (ordM pt m.1) =
      match keyM b φ ω pt m with
      | none => 0
      | some k => dvZ (smulZ c (pJ e F L b φ ρ k.val)) (mult (keyM b φ ω pt) k) := by
  unfold vX
  rw [keyOf_ordM, ordM_div, ordM_mod]
  by_cases hc : m.1.2.1.val * Bz s pt + m.1.2.2.val < P ∧
      patOf (xk b φ ((m.1.2.1.val * Bz s pt + m.1.2.2.val : ℕ) : ZMod P)) = pt
  · have hk : keyM b φ ω pt m = some ((m.1.2.1.val * Bz s pt + m.1.2.2.val : ℕ) : ZMod P) := by
      unfold keyM; rw [if_pos hc]
    rw [if_pos hc, hk]
    simp only
    have hv : (((m.1.2.1.val * Bz s pt + m.1.2.2.val : ℕ) : ZMod P)).val =
        m.1.2.1.val * Bz s pt + m.1.2.2.val := ZMod.val_cast_of_lt hc.1
    have hB := Bz_pos (s := s) pt
    have hl := m.1.2.2.isLt
    rw [hv, mult_keyM, if_pos hc.2, hv]
    congr 3
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hl, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  · have hk : keyM b φ ω pt m = none := by unfold keyM; rw [if_neg hc]
    rw [if_neg hc, hk]

open Classical in
theorem vD_eq (m : Mt b φ ω pt) : vD e F L b φ ω ρ pt m = vX e F L b φ ω ρ pt 1 (ordM pt m.1) := by
  rw [vX_ordM]; unfold vD; cases keyM b φ ω pt m <;> simp [smulZ_one]

open Classical in
theorem vS_eq (m : Mt b φ ω pt) :
    vS e F L b φ ω ρ pt m = vX e F L b φ ω ρ pt (Mc b φ ω pt) (ordM pt m.1) := by
  rw [vX_ordM]; unfold vS; cases keyM b φ ω pt m <;> simp

open Classical in
/-- **The per-pattern output from the match-key list.** -/
theorem outPt_eq (HK LK : List ℕ) (hK : KeysOK b φ ω pt HK LK) (N MM : ℕ) (u : Fin N → Fin MM) :
    outPt e F L N MM b φ ω ρ pt u =
      outL e F L b φ ω ρ pt N (allK (Bz s pt) (Rmax d ^ q) HK LK) (fun t => (u t).val) := by
  have hlen := length_allK b φ ω pt HK LK hK
  unfold outPt outL
  by_cases h1 : Valid pt ∧ TabOK pt ∧ Samp s pt ∧ 0 < Mc b φ ω pt
  · rw [if_pos h1, if_pos (by rw [hlen]; exact h1)]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : (u t).val < Mc b φ ω pt
    · rw [dif_pos ht, if_pos (by rw [hlen]; exact ht), vS_eq, enM_symm_ordM b φ ω pt HK LK hK _ ht,
        List.getD_eq_getElem _ _ (by rw [hlen]; exact ht)]
      congr 1; exact hlen.symm
    · rw [dif_neg ht, if_neg (by rw [hlen]; exact ht)]
  · rw [if_neg h1, if_neg (show ¬ (Valid pt ∧ TabOK pt ∧ Samp s pt ∧
      0 < (allK (Bz s pt) (Rmax d ^ q) HK LK).length) by rw [hlen]; exact h1)]
    split_ifs
    · rw [Finset.sum_congr rfl fun m _ => vD_eq e F L b φ ω ρ pt m]
      have hs := allK_sorted (Rq := Rmax d ^ q) (Bz_pos (s := s) pt) HK LK hK.hs hK.ls
      have hnd : (allK (Bz s pt) (Rmax d ^ q) HK LK).Nodup := hs.imp (fun h => Nat.ne_of_lt h)
      rw [← List.sum_toFinset _ hnd, allK_toFinset b φ ω pt HK LK hK]
      exact (Finset.sum_image (f := vX e F L b φ ω ρ pt 1)
        (fun a _ c _ h => ordM_mt_inj b φ ω pt h)).symm
    · rfl

open Classical in
/-- A match key with a valid frequency has positive multiplicity. -/
theorem mu_pos_of_mem (HK LK : List ℕ) (hK : KeysOK b φ ω pt HK LK) (x : ℕ)
    (hx : x ∈ allK (Bz s pt) (Rmax d ^ q) HK LK) (hP : keyOf (Bz s pt) (Rmax d ^ q) x < P)
    (hpt : patOf (xk b φ ((keyOf (Bz s pt) (Rmax d ^ q) x : ℕ) : ZMod P)) = pt) :
    0 < mu b φ ω pt (x / (Rmax d ^ q * Bz s pt)) (x % Bz s pt) := by
  obtain ⟨m, rfl⟩ := (mem_allK_iff b φ ω pt HK LK hK x).1 hx
  rw [keyOf_ordM] at hP hpt
  rw [ordM_div, ordM_mod]
  have hc : m.1.2.1.val * Bz s pt + m.1.2.2.val < P ∧
      patOf (xk b φ ((m.1.2.1.val * Bz s pt + m.1.2.2.val : ℕ) : ZMod P)) = pt := ⟨hP, hpt⟩
  set k : ZMod P := ((m.1.2.1.val * Bz s pt + m.1.2.2.val : ℕ) : ZMod P)
  have hk : keyM b φ ω pt m = some k := by unfold keyM; rw [if_pos hc]
  have hv : k.val = m.1.2.1.val * Bz s pt + m.1.2.2.val := ZMod.val_cast_of_lt hc.1
  have hB := Bz_pos (s := s) pt
  have hl := m.1.2.2.isLt
  have hm := mult_keyM b φ ω pt k
  rw [if_pos hpt, hv] at hm
  have e1 : (m.1.2.1.val * Bz s pt + m.1.2.2.val) / Bz s pt = m.1.2.1.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hl, zero_add]
  have e2 : (m.1.2.1.val * Bz s pt + m.1.2.2.val) % Bz s pt = m.1.2.2.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  rw [e1, e2] at hm
  rw [← hm]
  unfold mult
  exact Finset.card_pos.2 ⟨m, by simp [hk]⟩

open Classical in
/-- Bounds on the parts of a match key. -/
theorem mem_allK_parts (HK LK : List ℕ) (hK : KeysOK b φ ω pt HK LK) (x : ℕ)
    (hx : x ∈ allK (Bz s pt) (Rmax d ^ q) HK LK) :
    x / (Rmax d ^ q * Bz s pt) < Hc P (Bz s pt) ∧ x % Bz s pt < Bz s pt ∧
      keyOf (Bz s pt) (Rmax d ^ q) x = x / (Rmax d ^ q * Bz s pt) * Bz s pt + x % Bz s pt := by
  obtain ⟨m, rfl⟩ := (mem_allK_iff b φ ω pt HK LK hK x).1 hx
  rw [ordM_div, ordM_mod]
  exact ⟨m.1.2.1.isLt, m.1.2.2.isLt, by rw [keyOf_ordM]⟩

end

/-! ## Locating the `t`-th match key -/

theorem filter_lt_split (L : List ℕ) (a b : ℕ) (hab : a ≤ b) :
    (L.filter (· < b)).length =
      (L.filter (· < a)).length + (L.filter (fun x => decide (a ≤ x ∧ x < b))).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases h1 : x < a
    · have h2 : x < b := by omega
      rw [List.filter_cons_of_pos (by simpa using h2), List.filter_cons_of_pos (by simpa using h1),
        List.filter_cons_of_neg (by simp; omega)]
      simp only [List.length_cons]; omega
    · by_cases h2 : x < b
      · rw [List.filter_cons_of_pos (by simpa using h2), List.filter_cons_of_neg (by simpa using h1),
          List.filter_cons_of_pos (by simp; omega)]
        simp only [List.length_cons]; omega
      · rw [List.filter_cons_of_neg (by simpa using h2), List.filter_cons_of_neg (by simpa using h1),
          List.filter_cons_of_neg (by simp; omega)]
        exact ih

/-- The size of a group from two lower-bound counts. -/
theorem grp_length (B Rq : ℕ) (LK : List ℕ) (hk : ℕ) :
    (grp B Rq LK hk).length =
      (LK.filter (· < hk % Rq * B + B)).length - (LK.filter (· < hk % Rq * B)).length := by
  have := filter_lt_split LK (hk % Rq * B) (hk % Rq * B + B) (by omega)
  unfold grp; omega

/-- Prefix sums of the group sizes. -/
theorem preLen_grps (B Rq : ℕ) (HK LK : List ℕ) (i : ℕ) :
    preLen (grps B Rq HK LK) i = ((HK.map fun hk => (grp B Rq LK hk).length).take i).sum := by
  unfold preLen grps
  rw [← List.map_take, List.map_map, ← List.map_take]
  congr 2
  funext hk; simp

theorem cnt_mono (f : ℕ → ℕ) (hf : Monotone f) (v : ℕ) :
    ∀ m, (((List.range m).map f).filter (· < v)).length ≤ m ∧
      ∀ j < m, (f j < v ↔ j < (((List.range m).map f).filter (· < v)).length)
  | 0 => by simp
  | m + 1 => by
    obtain ⟨h1, h2⟩ := cnt_mono f hf v m
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append]
    by_cases hm : f m < v
    · have hc : (((List.range m).map f).filter (· < v)).length = m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · subst h0; simp
        · have := (h2 (m - 1) (by omega)).1 (lt_of_le_of_lt (hf (by omega)) hm); omega
      simp only [List.map_cons, List.map_nil, List.filter_cons, hm, decide_true, if_true, List.filter_nil,
        List.length_singleton]
      refine ⟨by omega, fun j hj => ?_⟩
      constructor
      · intro; omega
      · intro; exact lt_of_le_of_lt (hf (by omega)) hm
    · simp only [List.map_cons, List.map_nil, List.filter_cons, hm, decide_false, Bool.false_eq_true, if_false,
        List.filter_nil, List.length_nil, add_zero]
      refine ⟨by omega, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h2 j hj
      · constructor
        · intro h; exact absurd h hm
        · intro h; omega

/-- **The `t`-th match key**: the block index is one less than the number of prefix sums `≤ t` (a lower-bound
search for `t + 1` in the prefix sums), the offset in the low keys is a lower-bound count. -/
theorem allK_lookup {B Rq : ℕ} (HK LK : List ℕ) (hL : SSorted LK) (t : ℕ)
    (ht : t < (allK B Rq HK LK).length) (i : ℕ)
    (hi : i + 1 = (((List.range (HK.length + 1)).map (preLen (grps B Rq HK LK))).filter (· < t + 1)).length) :
    ∃ hiL : i < HK.length, preLen (grps B Rq HK LK) i ≤ t ∧
      t < preLen (grps B Rq HK LK) i + (grp B Rq LK HK[i]).length ∧
      ∃ h' : (LK.filter (· < HK[i] % Rq * B)).length + (t - preLen (grps B Rq HK LK) i) < LK.length,
        (allK B Rq HK LK)[t] = HK[i] * B + LK[(LK.filter (· < HK[i] % Rq * B)).length +
          (t - preLen (grps B Rq HK LK) i)] % B := by
  set S := preLen (grps B Rq HK LK)
  have hmono : Monotone S := fun a b h => preLen_mono _ h
  have hgl : (grps B Rq HK LK).length = HK.length := by simp [grps]
  have hend : S HK.length = (allK B Rq HK LK).length := by
    show preLen _ _ = _; rw [← hgl, preLen_length]; rfl
  have hS0 : S 0 = 0 := preLen_zero _
  obtain ⟨hc1, hc2⟩ := cnt_mono S hmono (t + 1) (HK.length + 1)
  rw [← hi] at hc1 hc2
  have hiL : i < HK.length := by
    by_contra hh
    have : i = HK.length := by omega
    have := (hc2 HK.length (by omega)).2 (by omega)
    omega
  have hle : S i ≤ t := by have := (hc2 i (by omega)).2 (by omega); omega
  have hgt : t < S (i + 1) := by
    have := hc2 (i + 1) (by omega)
    by_contra hh; push_neg at hh
    have := this.1 (by omega); omega
  have hsucc : S (i + 1) = S i + (grp B Rq LK HK[i]).length := by
    show preLen _ _ = preLen _ _ + _
    rw [preLen_succ _ i (by rw [hgl]; exact hiL)]
    simp [grps]
  rw [hsucc] at hgt
  obtain ⟨h, h', he⟩ := allK_getElem HK LK hL i t hiL hle hgt
  exact ⟨hiL, hle, hgt, h', he⟩

end SS.Fast.Impl.HL.OM
