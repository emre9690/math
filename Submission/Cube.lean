import Mathlib
import Submission.Statement

/-!
# Characters of the sign cube

Walsh characters `chi a`, their orthogonality, the degree of a character, and the
spaces `Poly k` of cube functions of Fourier degree at most `k`.
-/

open OAI.LeanBlast.GotsmanLinial
open scoped BigOperators

namespace AvgSens

variable {n : ℕ}

/-- The character indexed by `a`: the product of the coordinates `i` with `a i = true`. -/
noncomputable def chi (a x : Cube n) : ℝ := ∏ i, if a i then cubeCoord x i else 1

/-- The number of coordinates of `a` equal to `true`. -/
def deg (a : Cube n) : ℕ := (Finset.univ.filter fun i => a i = true).card

/-- Coordinatewise exclusive or. -/
def bxor (a b : Cube n) : Cube n := fun i => xor (a i) (b i)

/-- The indicator of one coordinate. -/
def single (i : Fin n) : Cube n := fun j => decide (j = i)

/-- The empty index. -/
def none : Cube n := fun _ => false

/-- The full index. -/
def full : Cube n := fun _ => true

lemma cubeCoord_mul_self (x : Cube n) (i : Fin n) : cubeCoord x i * cubeCoord x i = 1 := by
  unfold cubeCoord; split <;> norm_num

lemma cubeCoord_sq (x : Cube n) (i : Fin n) : cubeCoord x i ^ 2 = 1 := by
  rw [pow_two, cubeCoord_mul_self]

lemma chi_mul (a b x : Cube n) : chi a x * chi b x = chi (bxor a b) x := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := cubeCoord_mul_self x i
  cases ha : a i <;> cases hb : b i <;> simp [bxor, ha, hb, this]

lemma chi_none (x : Cube n) : chi none x = 1 := by
  simp [chi, none]

lemma chi_single (i : Fin n) (x : Cube n) : chi (single i) x = cubeCoord x i := by
  simp [chi, single, Finset.prod_ite_eq']

lemma cubeCoord_flip (i j : Fin n) (x : Cube n) :
    cubeCoord (OAI.LeanBlast.GotsmanLinial.flip i x) j = if j = i then -cubeCoord x j else cubeCoord x j := by
  unfold cubeCoord OAI.LeanBlast.GotsmanLinial.flip
  by_cases h : j = i
  · subst h; cases hx : x j <;> simp [hx]
  · simp [h]

lemma flip_flip (i : Fin n) (x : Cube n) : OAI.LeanBlast.GotsmanLinial.flip i (OAI.LeanBlast.GotsmanLinial.flip i x) = x := by
  funext j
  unfold OAI.LeanBlast.GotsmanLinial.flip
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Reversing one coordinate, as a permutation of the cube. -/
def flipEquiv (i : Fin n) : Cube n ≃ Cube n where
  toFun := OAI.LeanBlast.GotsmanLinial.flip i
  invFun := OAI.LeanBlast.GotsmanLinial.flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

lemma chi_flip (a x : Cube n) (i : Fin n) :
    chi a (OAI.LeanBlast.GotsmanLinial.flip i x) = if a i then -chi a x else chi a x := by
  unfold chi
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => if a j then cubeCoord x j else 1)
      (Finset.mem_univ i)]
  have h : ∀ j ∈ Finset.univ.erase i,
      (if a j then cubeCoord (OAI.LeanBlast.GotsmanLinial.flip i x) j else 1) = if a j then cubeCoord x j else 1 := by
    intro j hj
    rw [cubeCoord_flip, if_neg (Finset.ne_of_mem_erase hj)]
  rw [Finset.prod_congr rfl h, cubeCoord_flip]
  cases ha : a i <;> simp

lemma sum_chi {a : Cube n} (ha : a ≠ none) : ∑ x, chi a x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i = true := by
    by_contra h
    push Not at h
    exact ha (funext fun i => by simpa [none] using h i)
  have h := Equiv.sum_comp (flipEquiv i) (fun x => chi a x)
  have h2 : ∀ x, chi a (flipEquiv i x) = -chi a x := by
    intro x
    show chi a (OAI.LeanBlast.GotsmanLinial.flip i x) = _
    rw [chi_flip, if_pos hi]
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

lemma bxor_eq_none {a b : Cube n} : bxor a b = none ↔ a = b := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [bxor, none] at this
    revert this
    cases a i <;> cases b i <;> simp
  · rintro rfl
    funext i
    simp [bxor, none]

lemma card_cube : (Fintype.card (Cube n) : ℝ) = 2 ^ n := by
  simp [Cube]

lemma sum_chi_mul (a b : Cube n) :
    ∑ x, chi a x * chi b x = if a = b then (2 : ℝ) ^ n else 0 := by
  simp only [chi_mul]
  split_ifs with h
  · rw [bxor_eq_none.2 h]
    simp [chi_none]
  · exact sum_chi fun h' => h (bxor_eq_none.1 h')

lemma single_injective : Function.Injective (single : Fin n → Cube n) := by
  intro i j h
  have := congrFun h i
  simpa [single] using this

lemma sum_cubeCoord_mul (i j : Fin n) :
    ∑ x : Cube n, cubeCoord x i * cubeCoord x j = if i = j then (2 : ℝ) ^ n else 0 := by
  have := sum_chi_mul (single i) (single j)
  simp only [chi_single] at this
  rw [this]
  by_cases h : i = j
  · simp [h]
  · simp [h, single_injective.ne h]

lemma deg_bxor_le (a b : Cube n) : deg (bxor a b) ≤ deg a + deg b := by
  unfold deg
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, bxor] at hi ⊢
  rcases Bool.eq_false_or_eq_true (a i) with h | h <;>
    rcases Bool.eq_false_or_eq_true (b i) with h' | h' <;> simp [h, h'] at hi ⊢

lemma deg_single (i : Fin n) : deg (single i) = 1 := by
  unfold deg single
  rw [Finset.card_eq_one]
  exact ⟨i, by ext j; simp⟩

lemma deg_le (a : Cube n) : deg a ≤ n := by
  unfold deg
  simpa using Finset.card_le_univ (Finset.univ.filter fun i => a i = true)

lemma deg_eq_n {a : Cube n} (h : deg a = n) : a = full := by
  unfold deg at h
  have h2 : (Finset.univ.filter fun i => a i = true) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using h
  funext i
  have : i ∈ Finset.univ.filter fun i => a i = true := by rw [h2]; exact Finset.mem_univ i
  simpa [full] using this

/-- The centred degree of an index. -/
noncomputable def lam (a : Cube n) : ℝ := (deg a : ℝ) - (n : ℝ) / 2

lemma lam_eq (a : Cube n) : lam a = (1 / 2) * ∑ i, cubeCoord a i := by
  unfold lam deg cubeCoord
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  have : (n : ℝ) / 2 = ∑ _i : Fin n, (1 / 2 : ℝ) := by simp; ring
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases a i <;> norm_num

lemma sum_lam_sq : ∑ a : Cube n, lam a ^ 2 = (n : ℝ) * 2 ^ n / 4 := by
  simp only [lam_eq, mul_pow, pow_two (∑ i, cubeCoord _ i), Finset.sum_mul_sum]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (Cube n))), sum_cubeCoord_mul]
  simp
  ring

/-- The index with all coordinates reversed. -/
def compl (a : Cube n) : Cube n := fun i => !a i

/-- Complementation as a permutation. -/
def complEquiv : Cube n ≃ Cube n where
  toFun := compl
  invFun := compl
  left_inv a := by funext i; simp [compl]
  right_inv a := by funext i; simp [compl]

lemma lam_compl (a : Cube n) : lam (compl a) = -lam a := by
  rw [lam_eq, lam_eq, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cubeCoord compl
  cases a i <;> norm_num

/-- Cube functions of Fourier degree at most `k`. -/
noncomputable def Poly (n k : ℕ) : Submodule ℝ (Cube n → ℝ) :=
  Submodule.span ℝ (chi '' {a | deg a ≤ k})

lemma chi_mem_Poly {a : Cube n} {k : ℕ} (h : deg a ≤ k) : chi a ∈ Poly n k :=
  Submodule.subset_span ⟨a, h, rfl⟩

lemma Poly_mono {k l : ℕ} (h : k ≤ l) : Poly n k ≤ Poly n l :=
  Submodule.span_mono (Set.image_mono fun _ ha => le_trans ha h)

/-- Multiplying by a coordinate raises the degree by at most one. -/
lemma coord_mul_mem_Poly (i : Fin n) {k : ℕ} {φ : Cube n → ℝ} (h : φ ∈ Poly n k) :
    (fun x => cubeCoord x i * φ x) ∈ Poly n (k + 1) := by
  induction h using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨a, ha, rfl⟩ := hφ
    have : (fun x => cubeCoord x i * chi a x) = chi (bxor (single i) a) := by
      funext x; rw [← chi_single, chi_mul]
    rw [this]
    apply chi_mem_Poly
    have := deg_bxor_le (single i) a
    rw [deg_single] at this
    have ha' : deg a ≤ k := ha
    omega
  | zero =>
    have : (fun x => cubeCoord x i * (0 : Cube n → ℝ) x) = 0 := by funext x; simp
    rw [this]; exact Submodule.zero_mem _
  | add φ ψ _ _ hφ hψ =>
    have : (fun x => cubeCoord x i * (φ + ψ) x) =
        (fun x => cubeCoord x i * φ x) + fun x => cubeCoord x i * ψ x := by
      funext x; simp [mul_add]
    rw [this]; exact Submodule.add_mem _ hφ hψ
  | smul c φ _ hφ =>
    have : (fun x => cubeCoord x i * (c • φ) x) = c • fun x => cubeCoord x i * φ x := by
      funext x; simp; ring
    rw [this]; exact Submodule.smul_mem _ c hφ

/-- Three functions of total degree below `n` are orthogonal to full parity. -/
lemma sum_mul_full {r s d : ℕ} (hd : r + s + d < n) {φ ψ π : Cube n → ℝ}
    (hφ : φ ∈ Poly n r) (hψ : ψ ∈ Poly n s) (hπ : π ∈ Poly n d) :
    ∑ x, φ x * ψ x * π x * chi full x = 0 := by
  induction hφ using Submodule.span_induction with
  | zero => simp
  | add φ₁ φ₂ _ _ h₁ h₂ => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₁, h₂, add_zero]
  | smul c φ _ h =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc] at h ⊢
    rw [← Finset.mul_sum, h, mul_zero]
  | mem φ hφ =>
    obtain ⟨a, ha, rfl⟩ := hφ
    induction hψ using Submodule.span_induction with
    | zero => simp
    | add ψ₁ ψ₂ _ _ h₁ h₂ =>
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, h₁, h₂, add_zero]
    | smul c ψ _ h =>
      have : ∀ x, chi a x * (c • ψ) x * π x * chi full x = c * (chi a x * ψ x * π x * chi full x) := by
        intro x; simp; ring
      simp only [this]
      rw [← Finset.mul_sum, h, mul_zero]
    | mem ψ hψ =>
      obtain ⟨b, hb, rfl⟩ := hψ
      induction hπ using Submodule.span_induction with
      | zero => simp
      | add π₁ π₂ _ _ h₁ h₂ =>
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, h₁, h₂, add_zero]
      | smul c π _ h =>
        have : ∀ x, chi a x * chi b x * (c • π) x * chi full x =
            c * (chi a x * chi b x * π x * chi full x) := by
          intro x; simp; ring
        simp only [this]
        rw [← Finset.mul_sum, h, mul_zero]
      | mem π hπ =>
        obtain ⟨c, hc, rfl⟩ := hπ
        simp only [chi_mul]
        apply sum_chi
        intro h
        have h1 : bxor (bxor a b) c = full := by
          rw [bxor_eq_none] at h; exact h
        have h2 : deg (bxor (bxor a b) c) = n := by
          rw [h1]; simp [deg, full]
        have h3 := deg_bxor_le (bxor a b) c
        have h4 := deg_bxor_le a b
        have ha' : deg a ≤ r := ha
        have hb' : deg b ≤ s := hb
        have hc' : deg c ≤ d := hc
        omega

end AvgSens
