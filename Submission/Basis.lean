import Mathlib
import Submission.Cube

/-!
# A graded orthonormal basis for a weighted cube

For a nowhere vanishing `s : Cube n → ℝ` we orthonormalise the functions `s * chi a`, taken in an
order of nondecreasing degree.  The outcome is an orthogonal matrix `Q` whose row `a` is `s` times
a function of degree at most `deg a`, and is orthogonal to `s` times every function of smaller
degree.
-/

open OAI.LeanBlast.GotsmanLinial InnerProductSpace
open scoped BigOperators

namespace AvgSens

variable {n : ℕ}

/-- An enumeration of the indices in nondecreasing order of degree. -/
noncomputable def enum (n : ℕ) : Fin (Fintype.card (Cube n)) ≃ Cube n :=
  (Tuple.sort (deg ∘ (Fintype.equivFin (Cube n)).symm)).trans (Fintype.equivFin (Cube n)).symm

lemma enum_mono (n : ℕ) : Monotone (deg ∘ enum n) :=
  Tuple.monotone_sort (deg ∘ (Fintype.equivFin (Cube n)).symm)

/-- The weighted characters in the enumeration order. -/
noncomputable def wchar (s : Cube n → ℝ) (j : Fin (Fintype.card (Cube n))) :
    EuclideanSpace ℝ (Cube n) :=
  WithLp.toLp 2 fun x => s x * chi (enum n j) x

lemma inner_eq_sum (f g : EuclideanSpace ℝ (Cube n)) : inner ℝ f g = ∑ x, f x * g x := by
  simp [PiLp.inner_apply, mul_comm]

lemma wchar_linearIndependent {s : Cube n → ℝ} (hs : ∀ x, s x ≠ 0) :
    LinearIndependent ℝ (wchar s) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h1 : ∀ x, ∑ j, g j * chi (enum n j) x = 0 := by
    intro x
    have := congrArg (fun f : EuclideanSpace ℝ (Cube n) => f x) hg
    simp only [wchar, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, PiLp.zero_apply] at this
    have h2 : s x * ∑ j, g j * chi (enum n j) x = 0 := by
      rw [Finset.mul_sum, ← this]
      refine Finset.sum_congr rfl fun j _ => by ring
    exact (mul_eq_zero.1 h2).resolve_left (hs x)
  have h3 : ∑ x, (∑ j, g j * chi (enum n j) x) * chi (enum n k) x = 0 := by
    simp [h1]
  simp only [Finset.sum_mul] at h3
  rw [Finset.sum_comm] at h3
  have h4 : ∀ j, ∑ x, g j * chi (enum n j) x * chi (enum n k) x =
      if j = k then g j * 2 ^ n else 0 := by
    intro j
    simp only [mul_assoc]
    rw [← Finset.mul_sum, sum_chi_mul]
    by_cases h : j = k
    · simp [h]
    · simp [h, (enum n).injective.ne h]
  simp only [h4, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
  have : (2 : ℝ) ^ n ≠ 0 := by positivity
  exact (mul_eq_zero.1 h3).resolve_right this

/-- The orthonormalised weighted characters. -/
noncomputable def onb (s : Cube n → ℝ) (j : Fin (Fintype.card (Cube n))) :
    EuclideanSpace ℝ (Cube n) :=
  gramSchmidtNormed ℝ (wchar s) j

lemma onb_form (s : Cube n → ℝ) (j : Fin (Fintype.card (Cube n))) :
    ∃ φ ∈ Poly n (deg (enum n j)), ∀ x, onb s j x = s x * φ x := by
  have h1 : gramSchmidt ℝ (wchar s) j ∈ Submodule.span ℝ (wchar s '' Set.Iic j) :=
    gramSchmidt_mem_span ℝ (wchar s) le_rfl
  have h2 : onb s j ∈ Submodule.span ℝ (wchar s '' Set.Iic j) :=
    Submodule.smul_mem _ _ h1
  generalize onb s j = f at h2
  induction h2 using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact ⟨chi (enum n i), chi_mem_Poly (enum_mono n hi), fun x => rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun x => by simp⟩
  | add g₁ g₂ _ _ h₁ h₂ =>
    obtain ⟨φ₁, hφ₁, e₁⟩ := h₁
    obtain ⟨φ₂, hφ₂, e₂⟩ := h₂
    exact ⟨φ₁ + φ₂, Submodule.add_mem _ hφ₁ hφ₂, fun x => by simp [e₁, e₂, mul_add]⟩
  | smul c g _ h =>
    obtain ⟨φ, hφ, e⟩ := h
    exact ⟨c • φ, Submodule.smul_mem _ c hφ, fun x => by simp [e]; ring⟩

lemma onb_orth (s : Cube n → ℝ) (j : Fin (Fintype.card (Cube n))) {k : ℕ}
    (hk : k < deg (enum n j)) {ψ : Cube n → ℝ} (hψ : ψ ∈ Poly n k) :
    ∑ x, onb s j x * (s x * ψ x) = 0 := by
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨a, ha, rfl⟩ := hψ
    obtain ⟨i, rfl⟩ := (enum n).surjective a
    have hij : i < j := by
      by_contra h
      have := enum_mono n (not_lt.1 h)
      have ha' : deg (enum n i) ≤ k := ha
      simp only [Function.comp] at this
      omega
    have h0 : inner ℝ (gramSchmidt ℝ (wchar s) j) (wchar s i) = 0 :=
      gramSchmidt_inv_triangular ℝ (wchar s) hij
    have h1 : inner ℝ (onb s j) (wchar s i) = 0 := by
      unfold onb gramSchmidtNormed
      rw [inner_smul_left, h0, mul_zero]
    rw [inner_eq_sum] at h1
    exact h1
  | zero => simp
  | add ψ₁ ψ₂ _ _ h₁ h₂ =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h₁, h₂, add_zero]
  | smul c ψ _ h =>
    have : ∀ x, onb s j x * (s x * (c • ψ) x) = c * (onb s j x * (s x * ψ x)) := by
      intro x; simp; ring
    simp only [this]
    rw [← Finset.mul_sum, h, mul_zero]

/-- The graded orthogonal matrix: row `a` is the orthonormal vector attached to `a`. -/
noncomputable def gradedMatrix (s : Cube n → ℝ) : Matrix (Cube n) (Cube n) ℝ :=
  fun a x => onb s ((enum n).symm a) x

lemma gradedMatrix_orth {s : Cube n → ℝ} (hs : ∀ x, s x ≠ 0) :
    gradedMatrix s * (gradedMatrix s).transpose = 1 := by
  have ho : Orthonormal ℝ (onb s) := gramSchmidtNormed_orthonormal (wchar_linearIndependent hs)
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, gradedMatrix]
  rw [← inner_eq_sum, orthonormal_iff_ite.1 ho, Matrix.one_apply]
  simp

lemma gradedMatrix_form (s : Cube n → ℝ) (a : Cube n) :
    ∃ φ ∈ Poly n (deg a), ∀ x, gradedMatrix s a x = s x * φ x := by
  have := onb_form s ((enum n).symm a)
  simpa [gradedMatrix] using this

lemma gradedMatrix_perp (s : Cube n → ℝ) (a : Cube n) {k : ℕ} (hk : k < deg a)
    {ψ : Cube n → ℝ} (hψ : ψ ∈ Poly n k) :
    ∑ x, gradedMatrix s a x * (s x * ψ x) = 0 := by
  have := onb_orth s ((enum n).symm a) (k := k) (by simpa using hk) hψ
  simpa [gradedMatrix] using this

end AvgSens
