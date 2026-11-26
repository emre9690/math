import Submission.Fast.Det.Rank

/-!
# Keys of a product of lists, in odometer order

`pk R q L`: for lists `L 0, …, L (q-1)`, the keys `Σ_j r_j R^j` of all tuples `(r_j ∈ L j)`, digit `0` varying
fastest. `pk_get`: the `k`-th key is `keyAt R L q k`, read off the mixed-radix digits of `k`
(`(k / pre L j) % |L j|`, `pre L j = ∏_{i<j} |L i|`). Sorted when the lists are sorted with entries `< R`;
membership; length `pre L q`; the bridge to `Det.rcode`; saturated prefix products.
-/

open Finset

namespace SS.Fast.Impl.HL.ProdM

/-- The keys of all tuples, digit `0` fastest. -/
def pk (R : ℕ) : ℕ → (ℕ → List ℕ) → List ℕ
  | 0, _ => [0]
  | q + 1, L => (pk R q fun j => L (j + 1)).flatMap fun y => (L 0).map fun x => x + R * y

/-- The product of the first `j` lengths. -/
def pre (L : ℕ → List ℕ) (j : ℕ) : ℕ := ∏ i ∈ range j, (L i).length

/-- The partial key of index `k` over the first `j` digits. -/
def part (R : ℕ) (L : ℕ → List ℕ) (k j : ℕ) : ℕ :=
  ∑ i ∈ range j, (L i).getD ((k / pre L i) % (L i).length) 0 * R ^ i

/-- The key of index `k`. -/
def keyAt (R : ℕ) (L : ℕ → List ℕ) (q k : ℕ) : ℕ := part R L k q

theorem pre_zero (L : ℕ → List ℕ) : pre L 0 = 1 := by simp [pre]

theorem pre_succ (L : ℕ → List ℕ) (j : ℕ) : pre L (j + 1) = pre L j * (L j).length := by
  simp [pre, prod_range_succ]

theorem pre_succ' (L : ℕ → List ℕ) (j : ℕ) : pre L (j + 1) = (L 0).length * pre (fun i => L (i + 1)) j := by
  simp only [pre]; rw [prod_range_succ', mul_comm]

theorem part_succ (R : ℕ) (L : ℕ → List ℕ) (k j : ℕ) :
    part R L k (j + 1) = part R L k j + (L j).getD ((k / pre L j) % (L j).length) 0 * R ^ j := by
  simp [part, sum_range_succ]

theorem keyAt_succ (R : ℕ) (L : ℕ → List ℕ) (q k : ℕ) :
    keyAt R L (q + 1) k = (L 0).getD (k % (L 0).length) 0 + R * keyAt R (fun i => L (i + 1)) q (k / (L 0).length) := by
  simp only [keyAt, part]
  rw [sum_range_succ', mul_sum]
  simp only [pre_zero, Nat.div_one, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pre_succ', ← Nat.div_div_eq_div_mul, pow_succ]
  ring

theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ) (hf : ∀ a, (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, hf, ih, Nat.succ_mul, add_comm]

theorem getElem?_flatMap_const {α β : Type*} (f : α → List β) (c : ℕ) (hc : 0 < c) (hf : ∀ a, (f a).length = c) :
    ∀ (l : List α) (k : ℕ), (l.flatMap f)[k]? = (l[k / c]?).bind fun a => (f a)[k % c]?
  | [], k => by simp
  | a :: l, k => by
    rw [List.flatMap_cons]
    by_cases hk : k < c
    · rw [List.getElem?_append_left (by rw [hf]; exact hk), Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
      simp
    · push_neg at hk
      rw [List.getElem?_append_right (by rw [hf]; exact hk), hf, getElem?_flatMap_const f c hc hf l (k - c)]
      have h1 : k / c = (k - c) / c + 1 := by
        rw [Nat.div_eq_sub_div hc hk]
      have h2 : k % c = (k - c) % c := Nat.mod_eq_sub_mod hk
      rw [h1, h2]; simp

theorem length_pk (R : ℕ) : ∀ (q : ℕ) (L : ℕ → List ℕ), (pk R q L).length = pre L q
  | 0, L => by simp [pk, pre]
  | q + 1, L => by
    rw [pk, length_flatMap_const _ _ (L 0).length (by simp), length_pk R q, pre_succ', mul_comm]

theorem pk_get (R : ℕ) : ∀ (q : ℕ) (L : ℕ → List ℕ) (k : ℕ), k < pre L q → (pk R q L)[k]? = some (keyAt R L q k)
  | 0, L, k, hk => by
    rw [pre_zero] at hk
    have : k = 0 := by omega
    subst this; simp [pk, keyAt, part]
  | q + 1, L, k, hk => by
    rw [pre_succ'] at hk
    have hc : 0 < (L 0).length := by
      rcases Nat.eq_zero_or_pos (L 0).length with h | h
      · rw [h] at hk; omega
      · exact h
    rw [pk, getElem?_flatMap_const _ (L 0).length hc (by simp)]
    have hk' : k / (L 0).length < pre (fun i => L (i + 1)) q := by
      rw [Nat.div_lt_iff_lt_mul hc, mul_comm]; exact hk
    rw [pk_get R q _ _ hk']
    have hm : k % (L 0).length < (L 0).length := Nat.mod_lt _ hc
    simp only [Option.bind_some, List.getElem?_map, List.getElem?_eq_getElem hm, Option.map_some,
      keyAt_succ, List.getD_eq_getElem _ _ hm]

theorem pk_eq_map (R q : ℕ) (L : ℕ → List ℕ) : pk R q L = (List.range (pre L q)).map (keyAt R L q) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < pre L q
  · rw [pk_get R q L k hk]; simp [hk]
  · push_neg at hk
    rw [List.getElem?_eq_none (by rw [length_pk]; exact hk), List.getElem?_eq_none (by simpa using hk)]

/-- Sorted lists with entries below `R` give sorted keys. -/
theorem pk_sorted (R : ℕ) : ∀ (q : ℕ) (L : ℕ → List ℕ), (∀ j < q, (L j).Pairwise (· < ·) ∧ ∀ x ∈ L j, x < R) →
    (pk R q L).Pairwise (· < ·)
  | 0, L, _ => by simp [pk]
  | q + 1, L, h => by
    rw [pk, List.pairwise_flatMap]
    have ih := pk_sorted R q (fun j => L (j + 1)) (fun j hj => h (j + 1) (by omega))
    obtain ⟨h0s, h0r⟩ := h 0 (by omega)
    refine ⟨fun y _ => ?_, ?_⟩
    · rw [List.pairwise_map]; exact h0s.imp fun hab => by omega
    · refine ih.imp fun {y y'} hyy => ?_
      intro x hx x' hx'
      simp only [List.mem_map] at hx hx'
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨a', ha', rfl⟩ := hx'
      have h1 := h0r a ha
      have : R * (y + 1) ≤ R * y' := Nat.mul_le_mul_left R hyy
      nlinarith

/-- Membership in the keys. -/
theorem mem_pk (R : ℕ) : ∀ (q : ℕ) (L : ℕ → List ℕ) (x : ℕ),
    x ∈ pk R q L ↔ ∃ r : Fin q → ℕ, (∀ j : Fin q, r j ∈ L j) ∧ x = ∑ j, r j * R ^ (j : ℕ)
  | 0, L, x => by simp [pk]
  | q + 1, L, x => by
    rw [pk, List.mem_flatMap]
    constructor
    · rintro ⟨y, hy, hx⟩
      obtain ⟨r', hr', rfl⟩ := (mem_pk R q _ y).1 hy
      simp only [List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨Fin.cons a r', ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun j => ?_) (j : Fin (q + 1))
        · simpa using ha
        · simpa using hr' j
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
          mul_sum]
        congr 1; refine sum_congr rfl fun j _ => ?_; ring
    · rintro ⟨r, hr, rfl⟩
      refine ⟨∑ j : Fin q, r j.succ * R ^ (j : ℕ), (mem_pk R q _ _).2 ⟨fun j => r j.succ, fun j => hr j.succ, rfl⟩,
        ?_⟩
      simp only [List.mem_map]
      refine ⟨r 0, hr 0, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_sum]
      congr 1; refine sum_congr rfl fun j _ => ?_; ring

/-- The bridge to the table code. -/
theorem mem_pk_rcode {q d : ℕ} (L : ℕ → List ℕ) (hL : ∀ j < q, ∀ x ∈ L j, x < Checksum.Rmax d) (x : ℕ) :
    x ∈ pk (Checksum.Rmax d) q L ↔ ∃ r : Fin q → Fin (Checksum.Rmax d), (∀ j : Fin q, (r j : ℕ) ∈ L j) ∧ x = Det.rcode r := by
  rw [mem_pk]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun j => ⟨r j, hL j j.2 _ (hr j)⟩, hr, ?_⟩
    rw [Det.rcode_eq]
  · rintro ⟨r, hr, rfl⟩
    exact ⟨fun j => r j, hr, Det.rcode_eq r⟩

/-! ## Saturated prefix products -/

theorem min_mul_min (P c C : ℕ) : min (min P C * c) C = min (P * c) C := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; simp
  · by_cases hP : P ≤ C
    · rw [min_eq_left hP]
    · push_neg at hP
      rw [min_eq_right hP.le, min_eq_right (Nat.le_mul_of_pos_right C hc),
        min_eq_right (le_trans hP.le (Nat.le_mul_of_pos_right P hc))]

theorem sat_succ (L : ℕ → List ℕ) (C j : ℕ) :
    min (pre L (j + 1)) C = min (min (pre L j) C * (L j).length) C := by
  rw [min_mul_min, pre_succ]

theorem div_sat (L : ℕ → List ℕ) (C j k : ℕ) (hk : k < C) : k / min (pre L j) C = k / pre L j := by
  by_cases h : pre L j ≤ C
  · rw [min_eq_left h]
  · push_neg at h
    rw [min_eq_right h.le, Nat.div_eq_of_lt hk, Nat.div_eq_of_lt (by omega)]

end SS.Fast.Impl.HL.ProdM
