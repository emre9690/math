import Mathlib
import Submission.Cube

/-!
# The grading operator and the recovery of edges

`Q` is an orthogonal matrix whose rows are indexed by `Cube n` and graded by `deg`.  The grading
operator is `M = Qᵀ diag(lam) Q`.  If multiplication by each coordinate only joins rows whose
degrees differ by at most one, then the entries of `M` on the edges of the cube are at most `1/2`
in absolute value, and the number of edges on which a sign function `h` is constant is bounded by
twice the squared Hilbert–Schmidt norm of `M H + H M`.
-/

open OAI.LeanBlast.GotsmanLinial Matrix
open scoped BigOperators

namespace AvgSens

variable {n : ℕ}

/-- Square real matrices indexed by the cube. -/
abbrev Mat (n : ℕ) := Matrix (Cube n) (Cube n) ℝ

/-- The squared Hilbert–Schmidt norm. -/
def hs (B : Mat n) : ℝ := ∑ x, ∑ y, B x y ^ 2

lemma hs_eq_trace (B : Mat n) : hs B = (B * Bᵀ).trace := by
  simp [hs, Matrix.trace, Matrix.mul_apply, pow_two]

lemma hs_conj {Q : Mat n} (hQ : Q * Qᵀ = 1) (B : Mat n) : hs (Qᵀ * B * Q) = hs B := by
  rw [hs_eq_trace, hs_eq_trace]
  have : (Qᵀ * B * Q) * (Qᵀ * B * Q)ᵀ = Qᵀ * (B * Bᵀ * Q) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ, hQ, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, hQ, Matrix.mul_one]

lemma hs_conj' {Q : Mat n} (hQ : Qᵀ * Q = 1) (B : Mat n) : hs (Q * B * Qᵀ) = hs B := by
  have := hs_conj (Q := Qᵀ) (by simpa using hQ) B
  simpa using this

lemma hs_diagonal (v : Cube n → ℝ) : hs (diagonal v) = ∑ a, v a ^ 2 := by
  unfold hs
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [Matrix.diagonal_apply, Ne.symm hy]
  · simp

/-- Multiplication by the `i`-th coordinate. -/
noncomputable def zmat (i : Fin n) : Mat n := diagonal fun x => cubeCoord x i

/-- The grading operator attached to `Q`. -/
noncomputable def gradeOp (Q : Mat n) : Mat n := Qᵀ * diagonal lam * Q

/-- The quarter-turn sequence `(cos (k π / 2), sin (k π / 2))`. -/
noncomputable def cs : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 => (-(cs k).2, (cs k).1)

lemma cs_sq (k : ℕ) : (cs k).1 ^ 2 + (cs k).2 ^ 2 = 1 := by
  induction k with
  | zero => simp [cs]
  | succ k ih => simp only [cs]; linarith [ih]

lemma conj_symm (Q : Mat n) (v : Cube n → ℝ) : (Q * diagonal v * Qᵀ)ᵀ = Q * diagonal v * Qᵀ := by
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

lemma conj_symm' (Q : Mat n) (v : Cube n → ℝ) : (Qᵀ * diagonal v * Q)ᵀ = Qᵀ * diagonal v * Q := by
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

lemma hs_gradeOp {Q : Mat n} (hQ : Q * Qᵀ = 1) : hs (gradeOp Q) = (n : ℝ) * 2 ^ n / 4 := by
  unfold gradeOp
  rw [hs_conj hQ, hs_diagonal, sum_lam_sq]

lemma comm_entry (M : Mat n) (i : Fin n) (x y : Cube n) :
    (M * zmat i - zmat i * M) x y = M x y * (cubeCoord y i - cubeCoord x i) := by
  simp [zmat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

section Graded

variable {Q : Mat n} (hQ : Q * Qᵀ = 1)
  (hZ : ∀ (i : Fin n) (a b : Cube n), deg b + 1 < deg a → (Q * zmat i * Qᵀ) a b = 0)

include hQ in
lemma comm_eq (i : Fin n) : gradeOp Q * zmat i - zmat i * gradeOp Q =
    Qᵀ * (diagonal lam * (Q * zmat i * Qᵀ) - (Q * zmat i * Qᵀ) * diagonal lam) * Q := by
  have h' : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  unfold gradeOp
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h', Matrix.mul_one, ← Matrix.mul_assoc Qᵀ Q, h', Matrix.one_mul]

include hZ in
lemma deg_near {i : Fin n} {a b : Cube n} (h : (Q * zmat i * Qᵀ) a b ≠ 0) :
    deg a = deg b ∨ deg a = deg b + 1 ∨ deg b = deg a + 1 := by
  have h1 : ¬ deg b + 1 < deg a := fun hlt => h (hZ i a b hlt)
  have h2 : ¬ deg a + 1 < deg b := by
    intro hlt
    have hs := congrFun (congrFun (conj_symm Q fun x => cubeCoord x i) b) a
    rw [Matrix.transpose_apply] at hs
    exact h (by rw [zmat, hs]; exact hZ i b a hlt)
  omega

lemma lam_sub (a b : Cube n) : lam a - lam b = (deg a : ℝ) - deg b := by
  unfold lam; ring

include hQ hZ in
lemma hs_comm_le (i : Fin n) : hs (gradeOp Q * zmat i - zmat i * gradeOp Q) ≤ 2 ^ n := by
  have h' : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  rw [comm_eq hQ, hs_conj hQ]
  have h1 : hs (diagonal lam * (Q * zmat i * Qᵀ) - (Q * zmat i * Qᵀ) * diagonal lam) ≤
      hs (Q * zmat i * Qᵀ) := by
    unfold hs
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : (Q * zmat i * Qᵀ) a b = 0
    · simp [h]
    · have key : (lam a - lam b) ^ 2 ≤ 1 := by
        rw [lam_sub]
        rcases deg_near hZ h with e | e | e <;> rw [e] <;> push_cast <;> norm_num
      have : lam a * (Q * zmat i * Qᵀ) a b - (Q * zmat i * Qᵀ) a b * lam b =
          (lam a - lam b) * (Q * zmat i * Qᵀ) a b := by ring
      rw [this, mul_pow]
      nlinarith [sq_nonneg ((Q * zmat i * Qᵀ) a b)]
  refine le_trans h1 (le_of_eq ?_)
  rw [hs_conj' h', zmat, hs_diagonal]
  simp [cubeCoord_sq]

include hZ in
lemma comm_quarter (i : Fin n) :
    diagonal lam * (Q * zmat i * Qᵀ) - (Q * zmat i * Qᵀ) * diagonal lam =
      diagonal (fun a => (cs (deg a)).2) * (Q * zmat i * Qᵀ) * diagonal (fun a => (cs (deg a)).1) -
      diagonal (fun a => (cs (deg a)).1) * (Q * zmat i * Qᵀ) * diagonal (fun a => (cs (deg a)).2) := by
  ext a b
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul]
  by_cases h : (Q * zmat i * Qᵀ) a b = 0
  · simp [h]
  · have key : lam a - lam b = (cs (deg a)).2 * (cs (deg b)).1 - (cs (deg a)).1 * (cs (deg b)).2 := by
      rw [lam_sub]
      rcases deg_near hZ h with e | e | e
      · rw [e]; ring
      · rw [e]; simp only [cs]; push_cast; linarith [cs_sq (deg b)]
      · rw [e]; simp only [cs]; push_cast; linarith [cs_sq (deg a)]
    linear_combination (Q * zmat i * Qᵀ) a b * key

lemma quarter_bound {P₁ P₂ : Mat n} (h₁ : P₁ᵀ = P₁) (h₂ : P₂ᵀ = P₂)
    (hP : P₁ * P₁ + P₂ * P₂ = 1) (i : Fin n) (x y : Cube n) :
    |(P₁ * zmat i * P₂ - P₂ * zmat i * P₁) x y| ≤ 1 := by
  have e : (P₁ * zmat i * P₂ - P₂ * zmat i * P₁) x y =
      ∑ t, (P₁ x t * cubeCoord t i * P₂ t y - P₂ x t * cubeCoord t i * P₁ t y) := by
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    simp only [zmat, Matrix.mul_diagonal]
  have s₁ : ∀ u v : Cube n, P₁ u v = P₁ v u := fun u v => by
    have := congrFun (congrFun h₁ u) v
    rw [Matrix.transpose_apply] at this
    exact this.symm
  have s₂ : ∀ u v : Cube n, P₂ u v = P₂ v u := fun u v => by
    have := congrFun (congrFun h₂ u) v
    rw [Matrix.transpose_apply] at this
    exact this.symm
  have d : ∀ u : Cube n, ∑ t, (P₁ u t ^ 2 + P₂ u t ^ 2) = 1 := by
    intro u
    have := congrFun (congrFun hP u) u
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply_eq,
      ← Finset.sum_add_distrib] at this
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← s₁ u t, ← s₂ u t]; ring
  have t₁ : ∀ t, |P₁ x t * cubeCoord t i * P₂ t y - P₂ x t * cubeCoord t i * P₁ t y| ≤
      ((P₁ x t ^ 2 + P₂ x t ^ 2) + (P₁ y t ^ 2 + P₂ y t ^ 2)) / 2 := by
    intro t
    have hz := cubeCoord_mul_self t i
    rw [s₁ t y, s₂ t y]
    have q₁ : (P₁ x t - cubeCoord t i * P₂ y t) ^ 2 =
        P₁ x t ^ 2 - 2 * (P₁ x t * cubeCoord t i * P₂ y t) + P₂ y t ^ 2 := by
      linear_combination (P₂ y t) ^ 2 * hz
    have q₂ : (P₂ x t + cubeCoord t i * P₁ y t) ^ 2 =
        P₂ x t ^ 2 + 2 * (P₂ x t * cubeCoord t i * P₁ y t) + P₁ y t ^ 2 := by
      linear_combination (P₁ y t) ^ 2 * hz
    have q₃ : (P₁ x t + cubeCoord t i * P₂ y t) ^ 2 =
        P₁ x t ^ 2 + 2 * (P₁ x t * cubeCoord t i * P₂ y t) + P₂ y t ^ 2 := by
      linear_combination (P₂ y t) ^ 2 * hz
    have q₄ : (P₂ x t - cubeCoord t i * P₁ y t) ^ 2 =
        P₂ x t ^ 2 - 2 * (P₂ x t * cubeCoord t i * P₁ y t) + P₁ y t ^ 2 := by
      linear_combination (P₁ y t) ^ 2 * hz
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (P₁ x t + cubeCoord t i * P₂ y t),
        sq_nonneg (P₂ x t - cubeCoord t i * P₁ y t)]
    · nlinarith [sq_nonneg (P₁ x t - cubeCoord t i * P₂ y t),
        sq_nonneg (P₂ x t + cubeCoord t i * P₁ y t)]
  rw [e]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun t _ => t₁ t) ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib, d x, d y]
  norm_num

include hQ hZ in
lemma comm_entry_le (i : Fin n) (x y : Cube n) :
    |(gradeOp Q * zmat i - zmat i * gradeOp Q) x y| ≤ 1 := by
  have h' : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  rw [comm_eq hQ, comm_quarter hZ]
  have e : Qᵀ * (diagonal (fun a => (cs (deg a)).2) * (Q * zmat i * Qᵀ) *
        diagonal (fun a => (cs (deg a)).1) -
      diagonal (fun a => (cs (deg a)).1) * (Q * zmat i * Qᵀ) *
        diagonal (fun a => (cs (deg a)).2)) * Q =
      (Qᵀ * diagonal (fun a => (cs (deg a)).2) * Q) * zmat i *
        (Qᵀ * diagonal (fun a => (cs (deg a)).1) * Q) -
      (Qᵀ * diagonal (fun a => (cs (deg a)).1) * Q) * zmat i *
        (Qᵀ * diagonal (fun a => (cs (deg a)).2) * Q) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [e]
  refine quarter_bound (conj_symm' Q _) (conj_symm' Q _) ?_ i x y
  have a₁ : ∀ v : Cube n → ℝ, (Qᵀ * diagonal v * Q) * (Qᵀ * diagonal v * Q) =
      Qᵀ * diagonal (fun a => v a * v a) * Q := by
    intro v
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ, hQ, Matrix.one_mul, ← Matrix.mul_assoc (diagonal v),
      Matrix.diagonal_mul_diagonal]
  rw [a₁, a₁, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  have : (fun a : Cube n => (cs (deg a)).2 * (cs (deg a)).2 + (cs (deg a)).1 * (cs (deg a)).1) =
      fun _ => 1 := by
    funext a; linarith [cs_sq (deg a)]
  rw [this, Matrix.diagonal_one, Matrix.mul_one, h']

include hQ hZ in
/-- Entries of the grading operator off the diagonal are at most `1/2` in absolute value. -/
lemma gradeOp_sq_le {x y : Cube n} {i : Fin n} (h : x i ≠ y i) : gradeOp Q x y ^ 2 ≤ 1 / 4 := by
  have h1 := comm_entry_le hQ hZ i x y
  rw [comm_entry] at h1
  have h2 : (cubeCoord y i - cubeCoord x i) ^ 2 = 4 := by
    unfold cubeCoord
    cases hx : x i <;> cases hy : y i <;> simp_all <;> norm_num
  have h3 := abs_le.1 h1
  nlinarith [h3.1, h3.2]

end Graded

/-! ### Neighbours in the cube -/

lemma flip_ne (i : Fin n) (x : Cube n) : OAI.LeanBlast.GotsmanLinial.flip i x ≠ x := by
  intro h
  have := congrFun h i
  simp [OAI.LeanBlast.GotsmanLinial.flip] at this

lemma flip_apply_of_ne {i j : Fin n} (h : j ≠ i) (x : Cube n) :
    OAI.LeanBlast.GotsmanLinial.flip i x j = x j := by
  simp [OAI.LeanBlast.GotsmanLinial.flip, h]

lemma flip_apply_self (i : Fin n) (x : Cube n) :
    OAI.LeanBlast.GotsmanLinial.flip i x i = !x i := by
  simp [OAI.LeanBlast.GotsmanLinial.flip]

lemma flip_inj (x : Cube n) :
    Function.Injective fun i : Fin n => OAI.LeanBlast.GotsmanLinial.flip i x := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp only at this
  rw [flip_apply_self, flip_apply_of_ne hij] at this
  simp at this

/-- A vertex together with its neighbours. -/
noncomputable def nbrs (x : Cube n) : Finset (Cube n) :=
  insert x (Finset.univ.image fun i : Fin n => OAI.LeanBlast.GotsmanLinial.flip i x)

lemma sum_nbrs (x : Cube n) (F : Cube n → ℝ) :
    ∑ y ∈ nbrs x, F y = F x + ∑ i, F (OAI.LeanBlast.GotsmanLinial.flip i x) := by
  unfold nbrs
  rw [Finset.sum_insert, Finset.sum_image]
  · intro i _ j _ h; exact flip_inj x h
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i h; exact flip_ne i x h

lemma dist_flip (i : Fin n) (x : Cube n) :
    hammingDist x (OAI.LeanBlast.GotsmanLinial.flip i x) = 1 := by
  unfold hammingDist
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hj
    exact h (flip_apply_of_ne hj x).symm
  · rintro rfl
    rw [flip_apply_self]; simp

lemma two_le_dist {x y : Cube n} (hy : y ∉ nbrs x) : 2 ≤ hammingDist x y := by
  simp only [nbrs, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
    not_exists] at hy
  obtain ⟨hxy, hfl⟩ := hy
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hfl i)
  have hji : j ≠ i := by
    rintro rfl
    rw [flip_apply_self] at hj
    cases hx : x j <;> cases hy' : y j <;> simp_all
  rw [flip_apply_of_ne hji] at hj
  unfold hammingDist
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter fun k => x k ≠ y k := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hk with rfl | rfl
    · exact fun h => hi h.symm
    · exact hj
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair (Ne.symm hji)] at this

lemma edge_lower (x : Cube n) (g : Cube n → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ y, g y * (2 - (hammingDist x y : ℝ)) ≤
      2 * g x + ∑ i, g (OAI.LeanBlast.GotsmanLinial.flip i x) := by
  rw [← Finset.sum_add_sum_compl (nbrs x)]
  have h1 : ∑ y ∈ (nbrs x)ᶜ, g y * (2 - (hammingDist x y : ℝ)) ≤ 0 := by
    refine Finset.sum_nonpos fun y hy => ?_
    have h2 : (2 : ℝ) ≤ hammingDist x y := by
      exact_mod_cast two_le_dist (Finset.mem_compl.1 hy)
    nlinarith [hg y]
  rw [sum_nbrs]
  simp only [hammingDist_self, dist_flip]
  norm_num
  linarith

lemma edge_upper (x : Cube n) (g : Cube n → ℝ) (hg : ∀ y, 0 ≤ g y) :
    g x + ∑ i, g (OAI.LeanBlast.GotsmanLinial.flip i x) ≤ ∑ y, g y := by
  rw [← sum_nbrs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hg y

lemma sum_coord_sq (x y : Cube n) :
    ∑ i, (cubeCoord y i - cubeCoord x i) ^ 2 = 4 * (hammingDist x y : ℝ) := by
  unfold hammingDist
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cubeCoord
  cases hx : x i <;> cases hy : y i <;> simp <;> norm_num

section Edges

variable {Q : Mat n} (hQ : Q * Qᵀ = 1)
  (hZ : ∀ (i : Fin n) (a b : Cube n), deg b + 1 < deg a → (Q * zmat i * Qᵀ) a b = 0)

include hQ hZ in
/-- The total deficit of the edge entries from `1/4` is at most twice the diagonal energy. -/
lemma edge_deficit :
    ∑ x, ∑ i, (1 / 4 - gradeOp Q x (OAI.LeanBlast.GotsmanLinial.flip i x) ^ 2) ≤
      2 * ∑ x, gradeOp Q x x ^ 2 := by
  have ha : ∑ x, ∑ y, gradeOp Q x y ^ 2 = (n : ℝ) * 2 ^ n / 4 := hs_gradeOp hQ
  have hb : ∑ x, ∑ y, gradeOp Q x y ^ 2 * (hammingDist x y : ℝ) ≤ (n : ℝ) * 2 ^ n / 4 := by
    have h1 : ∑ i, hs (gradeOp Q * zmat i - zmat i * gradeOp Q) ≤ (n : ℝ) * 2 ^ n := by
      refine le_trans (Finset.sum_le_sum fun i _ => hs_comm_le hQ hZ i) ?_
      simp
    have h2 : ∑ i, hs (gradeOp Q * zmat i - zmat i * gradeOp Q) =
        4 * ∑ x, ∑ y, gradeOp Q x y ^ 2 * (hammingDist x y : ℝ) := by
      unfold hs
      simp only [comm_entry, mul_pow]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, sum_coord_sq]
      ring
    linarith
  have hc : ∑ x, ∑ y, gradeOp Q x y ^ 2 * (2 - (hammingDist x y : ℝ)) ≤
      ∑ x, (2 * gradeOp Q x x ^ 2 +
        ∑ i, gradeOp Q x (OAI.LeanBlast.GotsmanLinial.flip i x) ^ 2) :=
    Finset.sum_le_sum fun x _ => edge_lower x (fun y => gradeOp Q x y ^ 2) fun y => sq_nonneg _
  have hd : ∑ x, ∑ y, gradeOp Q x y ^ 2 * (2 - (hammingDist x y : ℝ)) =
      2 * ∑ x, ∑ y, gradeOp Q x y ^ 2 -
        ∑ x, ∑ y, gradeOp Q x y ^ 2 * (hammingDist x y : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have he : ∑ x, ∑ i, (1 / 4 - gradeOp Q x (OAI.LeanBlast.GotsmanLinial.flip i x) ^ 2) =
      (n : ℝ) * 2 ^ n / 4 - ∑ x, ∑ i, gradeOp Q x (OAI.LeanBlast.GotsmanLinial.flip i x) ^ 2 := by
    simp only [Finset.sum_sub_distrib]
    simp [card_cube]
    ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hc
  linarith

include hQ hZ in
/-- The number of edges on which a sign function is constant is at most twice the squared
Hilbert–Schmidt norm of the anticommutator of the grading operator with that function. -/
theorem edges_le (h : Cube n → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    ∑ x, ∑ i, (if h x = h (OAI.LeanBlast.GotsmanLinial.flip i x) then (1 : ℝ) else 0) ≤
      2 * hs (gradeOp Q * diagonal h + diagonal h * gradeOp Q) := by
  have hT : ∀ x y, (gradeOp Q * diagonal h + diagonal h * gradeOp Q) x y =
      gradeOp Q x y * (h x + h y) := by
    intro x y
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  have hsq : ∀ x, h x ^ 2 = 1 := fun x => by rcases hh x with e | e <;> rw [e] <;> norm_num
  -- lower bound for the anticommutator
  have h1 : ∑ x, (4 * gradeOp Q x x ^ 2 + ∑ i, 4 *
      ((if h x = h (OAI.LeanBlast.GotsmanLinial.flip i x) then (1 : ℝ) else 0) *
        gradeOp Q x (OAI.LeanBlast.GotsmanLinial.flip i x) ^ 2)) ≤
      hs (gradeOp Q * diagonal h + diagonal h * gradeOp Q) := by
    unfold hs
    refine Finset.sum_le_sum fun x _ => ?_
    refine le_trans ?_ (edge_upper x
      (fun y => (gradeOp Q * diagonal h + diagonal h * gradeOp Q) x y ^ 2) fun y => sq_nonneg _)
    simp only [hT, mul_pow]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
    · nlinarith [hsq x, sq_nonneg (gradeOp Q x x)]
    · split_ifs with e
      · rw [← e]; nlinarith [hsq x, sq_nonneg (gradeOp Q x (OAI.LeanBlast.GotsmanLinial.flip i x))]
      · nlinarith [sq_nonneg (gradeOp Q x (OAI.LeanBlast.GotsmanLinial.flip i x)),
          sq_nonneg (h x + h (OAI.LeanBlast.GotsmanLinial.flip i x))]
  -- upper bound for the count
  have h2 : ∑ x, ∑ i, (if h x = h (OAI.LeanBlast.GotsmanLinial.flip i x) then (1 : ℝ) else 0) / 4 ≤
      ∑ x, ∑ i, ((if h x = h (OAI.LeanBlast.GotsmanLinial.flip i x) then (1 : ℝ) else 0) *
          gradeOp Q x (OAI.LeanBlast.GotsmanLinial.flip i x) ^ 2 +
        (1 / 4 - gradeOp Q x (OAI.LeanBlast.GotsmanLinial.flip i x) ^ 2)) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
    have hle : gradeOp Q x (OAI.LeanBlast.GotsmanLinial.flip i x) ^ 2 ≤ 1 / 4 :=
      gradeOp_sq_le hQ hZ (i := i) (by rw [flip_apply_self]; simp)
    split_ifs <;> linarith
  have h3 := edge_deficit hQ hZ
  have hS : 0 ≤ ∑ x, ∑ i, (if h x = h (OAI.LeanBlast.GotsmanLinial.flip i x) then (1 : ℝ) else 0) *
      gradeOp Q x (OAI.LeanBlast.GotsmanLinial.flip i x) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h1 h2
  linarith

end Edges

section Anticommutator

variable {Q : Mat n} (hQ : Q * Qᵀ = 1)

include hQ in
/-- A dual certificate bounds the anticommutator. -/
theorem hs_anti_le (h : Cube n → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) (A : Cube n → ℝ)
    (hA : ∀ a b, (Q * diagonal h * Qᵀ) a b ≠ 0 → (lam a + lam b) ^ 2 ≤ A a + A b) :
    hs (gradeOp Q * diagonal h + diagonal h * gradeOp Q) ≤ 2 * ∑ a, A a := by
  have h' : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have e : gradeOp Q * diagonal h + diagonal h * gradeOp Q =
      Qᵀ * (diagonal lam * (Q * diagonal h * Qᵀ) + (Q * diagonal h * Qᵀ) * diagonal lam) * Q := by
    unfold gradeOp
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [h', Matrix.mul_one, ← Matrix.mul_assoc Qᵀ Q, h', Matrix.one_mul]
  rw [e, hs_conj hQ]
  have hsq : (fun x => h x * h x) = fun _ => (1 : ℝ) := by
    funext x; rcases hh x with e | e <;> rw [e] <;> norm_num
  have hone : (Q * diagonal h * Qᵀ) * (Q * diagonal h * Qᵀ) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, h', Matrix.one_mul, ← Matrix.mul_assoc (diagonal h),
      Matrix.diagonal_mul_diagonal, hsq, Matrix.diagonal_one, Matrix.one_mul, hQ]
  have hsym : ∀ a b, (Q * diagonal h * Qᵀ) a b = (Q * diagonal h * Qᵀ) b a := by
    intro a b
    have := congrFun (congrFun (conj_symm Q h) b) a
    rw [Matrix.transpose_apply] at this
    exact this
  have hrow : ∀ a, ∑ b, (Q * diagonal h * Qᵀ) a b ^ 2 = 1 := by
    intro a
    have := congrFun (congrFun hone a) a
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hsym a b]; ring
  have hcol : ∀ b, ∑ a, (Q * diagonal h * Qᵀ) a b ^ 2 = 1 := by
    intro b
    rw [← hrow b]
    exact Finset.sum_congr rfl fun a _ => by rw [hsym]
  calc hs (diagonal lam * (Q * diagonal h * Qᵀ) + (Q * diagonal h * Qᵀ) * diagonal lam)
      ≤ ∑ a, ∑ b, (Q * diagonal h * Qᵀ) a b ^ 2 * (A a + A b) := by
        unfold hs
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hz : (Q * diagonal h * Qᵀ) a b = 0
        · simp [hz]
        · have := hA a b hz
          have e2 : lam a * (Q * diagonal h * Qᵀ) a b + (Q * diagonal h * Qᵀ) a b * lam b =
              (Q * diagonal h * Qᵀ) a b * (lam a + lam b) := by ring
          rw [e2, mul_pow]
          exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    _ = 2 * ∑ a, A a := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun a b => (Q * diagonal h * Qᵀ) a b ^ 2 * A b)]
        simp only [← Finset.sum_mul, hrow, hcol]
        ring

end Anticommutator

end AvgSens
