import Mathlib
import Submission.Statement
import Submission.Cube
import Submission.Cert
import Submission.Binom
import Submission.Core

/-!
# The average sensitivity bound

Assembly: evaluation of a polynomial on the cube has Fourier degree at most its total degree, zeros
are removed by a small shift, and the dual certificates together with Wallis' bound give
`AS ≤ C d √n` for every `C` with `32 ≤ C² π`.
-/

open OAI.LeanBlast.GotsmanLinial
open scoped BigOperators

namespace AvgSens

variable {n : ℕ}

/-! ### Polynomials on the cube -/

/-- The parity pattern of an exponent vector. -/
def par (m : Fin n →₀ ℕ) : Cube n := fun i => decide (m i % 2 = 1)

lemma pow_coord (x : Cube n) (i : Fin n) (k : ℕ) :
    cubeCoord x i ^ k = if k % 2 = 1 then cubeCoord x i else 1 := by
  have h := cubeCoord_sq x i
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [pow_mul, h, one_pow, if_neg (by omega)]
  · rw [pow_succ, pow_mul, h, one_pow, if_pos (by omega), one_mul]

lemma monomial_eq (m : Fin n →₀ ℕ) (x : Cube n) :
    ∏ i, cubeCoord x i ^ m i = chi (par m) x := by
  unfold chi
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_coord]
  simp [par]

lemma deg_par_le (m : Fin n →₀ ℕ) : deg (par m) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  unfold deg
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold par
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · exact Nat.zero_le _

lemma value_mem_Poly {d : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    (fun x => polynomialValue p x) ∈ Poly n d := by
  have e : (fun x => polynomialValue p x) = ∑ m ∈ p.support, p.coeff m • chi (par m) := by
    funext x
    unfold polynomialValue
    rw [MvPolynomial.eval_eq', Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq]; rfl
  rw [e]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (chi_mem_Poly ?_)
  exact le_trans (deg_par_le m) (le_trans (MvPolynomial.le_totalDegree hm) hp)

lemma const_mem_Poly (c : ℝ) (d : ℕ) : (fun _ : Cube n => c) ∈ Poly n d := by
  have : (fun _ : Cube n => c) = c • chi none := by
    funext x; simp [chi_none]
  rw [this]
  refine Submodule.smul_mem _ _ (chi_mem_Poly ?_)
  simp [deg, none]

/-- A small positive shift removes the zeros of a cube function without changing its signs. -/
lemma exists_shift (q : Cube n → ℝ) :
    ∃ ε : ℝ, ∀ x, q x + ε ≠ 0 ∧ thresholdSign (q x + ε) = thresholdSign (q x) := by
  have key : ∃ ε : ℝ, 0 < ε ∧ ∀ x, q x < 0 → q x + ε < 0 := by
    by_cases hne : (Finset.univ.filter fun x => q x < 0).Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image _ (fun x => -q x) hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hmin
      exact ⟨-q x0 / 2, by linarith, fun x hx => by have := hmin x hx; linarith⟩
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      exact absurd ⟨x, by simpa using hx⟩ hne
  obtain ⟨ε, hε, h⟩ := key
  refine ⟨ε, fun x => ?_⟩
  unfold thresholdSign
  rcases lt_or_ge (q x) 0 with hx | hx
  · have := h x hx
    exact ⟨by linarith, by rw [if_neg (by linarith), if_neg (by linarith)]⟩
  · exact ⟨by linarith, by rw [if_pos (by linarith), if_pos hx]⟩

lemma avgSens_eq (f : Cube n → ℝ) :
    averageSensitivity f * 2 ^ n = ∑ x, ∑ i,
      (if f x = f (OAI.LeanBlast.GotsmanLinial.flip i x) then (0 : ℝ) else 1) := by
  unfold averageSensitivity sensitiveVertices
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_cancel₀ _ (by positivity), Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : f x = f (OAI.LeanBlast.GotsmanLinial.flip i x) <;> simp [h]

/-! ### The certificate totals -/

lemma sum_pair (A : Cube n → ℝ) : 2 * ∑ a, A a = ∑ a, (A a + A (compl a)) := by
  have h : ∑ x, A (compl x) = ∑ x, A x := Equiv.sum_comp (complEquiv (n := n)) A
  rw [Finset.sum_add_distrib, h]
  ring

/-- Sensitive edges in even dimension. -/
theorem count_even {d : ℕ} {q : Cube n → ℝ} (hq : q ∈ Poly n d) (hq0 : ∀ x, q x ≠ 0) :
    ∑ x, ∑ i, (if thresholdSign (q x) = thresholdSign (q (OAI.LeanBlast.GotsmanLinial.flip i x))
      then (0 : ℝ) else 1) ≤ 8 * d * ∑ a : Cube n, |lam a| := by
  have h := core hq hq0 (fun a => certE d (lam a)) (by
    intro a b hab
    refine certE_dual (Nat.cast_nonneg d) ?_
    have : (n : ℝ) ≤ (deg a : ℝ) + deg b + d := by exact_mod_cast hab
    unfold lam; linarith)
  have h2 := sum_pair fun a : Cube n => certE d (lam a)
  simp only [lam_compl, certE_symm] at h2
  rw [← Finset.mul_sum] at h2
  linarith

/-- Sensitive edges in odd dimension. -/
theorem count_odd {d : ℕ} (hd : 1 ≤ d) {q : Cube n → ℝ} (hq : q ∈ Poly n d)
    (hq0 : ∀ x, q x ≠ 0) (hn : Odd n) :
    ∑ x, ∑ i, (if thresholdSign (q x) = thresholdSign (q (OAI.LeanBlast.GotsmanLinial.flip i x))
      then (0 : ℝ) else 1) ≤ 8 * d * ∑ a : Cube n, |lam a| - (d + 1) * 2 ^ n := by
  obtain ⟨m, rfl⟩ := hn
  have hl : ∀ a : Cube (2 * m + 1), lam a ≤ -(1 / 2) ∨ 1 / 2 ≤ lam a := by
    intro a
    unfold lam
    rcases Nat.lt_or_ge m (deg a) with h | h
    · right
      have : (m : ℝ) + 1 ≤ deg a := by exact_mod_cast h
      push_cast; linarith
    · left
      have : (deg a : ℝ) ≤ m := by exact_mod_cast h
      push_cast; linarith
  have h := core hq hq0 (fun a => certO d (lam a)) (by
    intro a b hab
    refine certO_dual (by exact_mod_cast hd) (hl a) (hl b) ?_
    rcases Nat.eq_or_lt_of_le hab with e | e
    · left
      have : ((2 * m + 1 : ℕ) : ℝ) = (deg a : ℝ) + deg b + d := by exact_mod_cast e
      unfold lam; linarith
    · right
      have : ((2 * m + 1 : ℕ) : ℝ) + 1 ≤ (deg a : ℝ) + deg b + d := by exact_mod_cast e
      unfold lam; linarith)
  have h2 := sum_pair fun a : Cube (2 * m + 1) => certO d (lam a)
  have h3 : ∀ a : Cube (2 * m + 1), certO d (lam a) + certO d (lam (compl a)) =
      4 * d * |lam a| - (d + 1) / 2 := by
    intro a
    rw [lam_compl]
    refine certO_symm _ ?_
    rcases hl a with h | h <;> linarith
  simp only [h3] at h2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_cube] at h2
  linarith

/-! ### Numerical estimates -/

lemma le_of_sq_le' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (abs_le_of_sq_le_sq' h hb).2

lemma sq_le_of_le_pi_mul {t K b : ℝ} (h : K ≤ Real.pi * t ^ 2) (hK : 3.15 * b ^ 2 < K) :
    b ^ 2 ≤ t ^ 2 := by
  by_contra hlt
  push Not at hlt
  have := mul_le_mul Real.pi_lt_d2.le hlt.le (sq_nonneg t) (by norm_num : (0 : ℝ) ≤ 3.15)
  linarith

lemma bound_even {m : ℕ} {T d C : ℝ} (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hCπ : 32 ≤ C ^ 2 * Real.pi)
    (hT : T * 4 ^ m ≤ 8 * d * (m * m.centralBinom)) :
    T ≤ C * d * Real.sqrt ((2 * m : ℕ) : ℝ) := by
  have hW := centralBinom_sq_le m
  have hπ := Real.pi_pos
  set c : ℝ := (m.centralBinom : ℝ) with hc
  set r : ℝ := Real.sqrt ((2 * m : ℕ) : ℝ) with hr
  have hr2 : r ^ 2 = 2 * m := by
    rw [hr, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h16 : (0 : ℝ) < 16 ^ m := by positivity
  have h4 : (4 : ℝ) ^ m * 4 ^ m = 16 ^ m := by rw [← mul_pow]; norm_num
  have key : 8 * m * c ≤ C * r * 4 ^ m := by
    refine le_of_sq_le' (by positivity) ?_
    have hpos : (0 : ℝ) < (2 * m + 1) ^ 2 * Real.pi := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    have s1 : (8 * m * c) ^ 2 * ((2 * m + 1) ^ 2 * Real.pi) ≤
        64 * m ^ 2 * (16 ^ m * (4 * (m + 1))) := by
      have := mul_le_mul_of_nonneg_left hW (show (0 : ℝ) ≤ 64 * m ^ 2 by positivity)
      linarith
    have s2 : 64 * (m : ℝ) ^ 2 * (16 ^ m * (4 * (m + 1))) ≤
        16 ^ m * (2 * m) * 32 * (2 * m + 1) ^ 2 := by
      have : (0 : ℝ) ≤ 16 ^ m * m := by positivity
      nlinarith
    have s3 : (16 : ℝ) ^ m * (2 * m) * 32 * (2 * m + 1) ^ 2 ≤
        (C * r * 4 ^ m) ^ 2 * ((2 * m + 1) ^ 2 * Real.pi) := by
      have e : (C * r * 4 ^ m) ^ 2 * ((2 * m + 1) ^ 2 * Real.pi) =
          16 ^ m * (2 * m) * (2 * m + 1) ^ 2 * (C ^ 2 * Real.pi) := by
        rw [mul_pow, mul_pow, hr2, pow_two ((4 : ℝ) ^ m), h4]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hCπ
        (show (0 : ℝ) ≤ 16 ^ m * (2 * m) * (2 * m + 1) ^ 2 by positivity)
      linarith
    linarith
  have h4pos : (0 : ℝ) < 4 ^ m := by positivity
  refine le_of_mul_le_mul_right ?_ h4pos
  have := mul_le_mul_of_nonneg_left key hd
  linarith

lemma bound_odd {m : ℕ} {T d C : ℝ} (hd : 1 ≤ d) (hC : 0 ≤ C)
    (hCπ : 32 ≤ C ^ 2 * Real.pi) (hm : 1 ≤ m ∨ d = 1)
    (hT : T * 2 ^ (2 * m + 1) ≤
      8 * d * ((2 * m + 1) * m.centralBinom) - (d + 1) * 2 ^ (2 * m + 1)) :
    T ≤ C * d * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
  have hW := centralBinom_sq_le m
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  set c : ℝ := (m.centralBinom : ℝ) with hc
  set r : ℝ := Real.sqrt ((2 * m + 1 : ℕ) : ℝ) with hr
  have hr2 : r ^ 2 = 2 * m + 1 := by
    rw [hr, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h4 : (4 : ℝ) ^ m * 4 ^ m = 16 ^ m := by rw [← mul_pow]; norm_num
  have h4pos : (0 : ℝ) < 4 ^ m := by positivity
  have h2 : (2 : ℝ) ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]; norm_num; ring
  rw [h2] at hT
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  -- compare `4 (2m+1) c / 4^m` with `1 + C r`
  set v : ℝ := C * r with hv
  have hv0 : 0 ≤ v := mul_nonneg hC hr0
  have hv2 : 32 * (2 * m + 1) ≤ Real.pi * v ^ 2 := by
    rw [hv, mul_pow, hr2]
    have := mul_le_mul_of_nonneg_left hCπ (show (0 : ℝ) ≤ 2 * m + 1 by positivity)
    linarith
  rcases hm with hm | hd1
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hv5 : 5 ≤ v := by
      exact le_of_sq_le' hv0 (sq_le_of_le_pi_mul (K := 96) (by linarith) (by norm_num))
    have key : 4 * (2 * m + 1) * c ≤ (1 + v) * 4 ^ m := by
      refine le_of_sq_le' (by positivity) ?_
      refine le_of_mul_le_mul_right ?_ hπ
      have e1 : (4 * (2 * m + 1) * c) ^ 2 * Real.pi = 16 * (c ^ 2 * (2 * m + 1) ^ 2 * Real.pi) := by
        ring
      have e2 : ((1 + v) * 4 ^ m) ^ 2 * Real.pi = 16 ^ m * (Real.pi * (1 + v) ^ 2) := by
        rw [mul_pow, pow_two ((4 : ℝ) ^ m), h4]; ring
      rw [e1, e2]
      have h16 : (0 : ℝ) ≤ 16 ^ m := by positivity
      have s : 64 * ((m : ℝ) + 1) ≤ Real.pi * (1 + v) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left s h16
      linarith
    have hd0 : (0 : ℝ) ≤ d := by linarith
    refine le_of_mul_le_mul_right ?_ h4pos
    have := mul_le_mul_of_nonneg_left key hd0
    have e : C * d * r = d * v := by rw [hv]; ring
    rw [e]
    nlinarith
  · subst hd1
    have hm' : m = 0 ∨ 1 ≤ m := by omega
    rcases hm' with rfl | hm
    · have hr1 : r = 1 := by rw [hr]; norm_num
      simp only [Nat.centralBinom_zero, hc] at hT
      norm_num at hT
      have hC2 : 2 ≤ C :=
        le_of_sq_le' hC (sq_le_of_le_pi_mul (K := 32) (by rw [mul_comm]; exact hCπ) (by norm_num))
      rw [hr1]
      linarith
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hv5 : 5 ≤ v := by
        exact le_of_sq_le' hv0 (sq_le_of_le_pi_mul (K := 96) (by linarith) (by norm_num))
      have key : 4 * (2 * m + 1) * c ≤ (1 + v) * 4 ^ m := by
        refine le_of_sq_le' (by positivity) ?_
        refine le_of_mul_le_mul_right ?_ hπ
        have e1 : (4 * (2 * m + 1) * c) ^ 2 * Real.pi =
            16 * (c ^ 2 * (2 * m + 1) ^ 2 * Real.pi) := by ring
        have e2 : ((1 + v) * 4 ^ m) ^ 2 * Real.pi = 16 ^ m * (Real.pi * (1 + v) ^ 2) := by
          rw [mul_pow, pow_two ((4 : ℝ) ^ m), h4]; ring
        rw [e1, e2]
        have h16 : (0 : ℝ) ≤ 16 ^ m := by positivity
        have s : 64 * ((m : ℝ) + 1) ≤ Real.pi * (1 + v) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left s h16
        linarith
      refine le_of_mul_le_mul_right ?_ h4pos
      have e : C * 1 * r = v := by rw [hv]; ring
      rw [e]
      nlinarith

/-! ### The bound for every admissible constant -/

theorem avgSens_le {C : ℝ} (hC : 0 ≤ C) (hCπ : 32 ≤ C ^ 2 * Real.pi) (n d : ℕ) (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hdn : d ≤ n) (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    averageSensitivity (polynomialThreshold p) ≤ C * d * Real.sqrt (n : ℝ) := by
  obtain ⟨ε, hε⟩ := exists_shift fun x : Cube n => polynomialValue p x
  set q : Cube n → ℝ := fun x => polynomialValue p x + ε with hq_def
  have hq : q ∈ Poly n d := Submodule.add_mem _ (value_mem_Poly p hp) (const_mem_Poly ε d)
  have hq0 : ∀ x, q x ≠ 0 := fun x => (hε x).1
  have hf : polynomialThreshold p = fun x => thresholdSign (q x) := by
    funext x
    exact ((hε x).2).symm
  have hAS := avgSens_eq (polynomialThreshold p)
  rw [hf] at hAS ⊢
  simp only at hAS
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hsum := sum_abs_lam N
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rcases Nat.even_or_odd (N + 1) with he | ho
  · obtain ⟨k, hk⟩ : ∃ k, N = 2 * k + 1 := by
      obtain ⟨j, hj⟩ := he
      exact ⟨j - 1, by omega⟩
    subst hk
    have hcount := count_even hq hq0
    rw [hsum] at hcount
    have e1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have e2 : ((2 * k + 1).choose (k + 1) : ℝ) * 2 = ((k + 1).centralBinom : ℝ) := by
      have h1 : (k + 1).centralBinom = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := by
        rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
          Nat.choose_succ_succ]
      rw [h1, Nat.choose_symm_half]
      push_cast; ring
    rw [e1] at hcount
    have hT : averageSensitivity (fun x => thresholdSign (q x)) * 4 ^ (k + 1) ≤
        8 * d * (((k + 1 : ℕ) : ℝ) * (k + 1).centralBinom) := by
      have e3 : (2 : ℝ) ^ (2 * k + 1 + 1) = 4 ^ (k + 1) := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
      rw [e3] at hAS
      rw [hAS, ← e2]
      push_cast at hcount ⊢
      linarith
    have := bound_even (by linarith) hC hCπ hT
    rwa [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at this
  · obtain ⟨m, hm⟩ : ∃ m, N = 2 * m := by
      obtain ⟨j, hj⟩ := ho
      exact ⟨j, by omega⟩
    subst hm
    have hcount := count_odd hd hq hq0 ho
    rw [hsum] at hcount
    have e1 : (2 * m + 1) / 2 = m := by omega
    rw [e1, ← Nat.centralBinom_eq_two_mul_choose] at hcount
    have hT : averageSensitivity (fun x => thresholdSign (q x)) * 2 ^ (2 * m + 1) ≤
        8 * d * ((2 * m + 1) * (m.centralBinom : ℝ)) - (d + 1) * 2 ^ (2 * m + 1) := by
      rw [hAS]
      push_cast at hcount ⊢
      linarith
    refine bound_odd hd' hC hCπ ?_ hT
    rcases Nat.eq_zero_or_pos m with rfl | h
    · right
      have : d = 1 := by omega
      exact_mod_cast this
    · left; exact h

/-- A lower bound for `π` with 38 decimals. -/
theorem pi_gt_d38 : (3.14159265358979323846264338327950288419 : ℝ) < Real.pi := by
  pi_lower_bound [
    798266117075410257458/564459384575477049359,
    734809258163279252697/397675904869286792423,
    520562265976826901587/265380341843429803884,
    2706353613282721878369/1359724250558241115738,
    7686493184338717855793/3847881533994363573360,
    32240776948671827178876/16125245096678157623599,
    30877972573728158191827/15440148901679710014536,
    206347317444609726220124/103175600973835652836699,
    300251844628941697186406/150126628838973852225729,
    558678774051184660832531/279339715682259405342878,
    1654349590326402946931789/827175038466083188134874,
    321145203096133331426393/160572613355658521587236,
    684056235112588507656471/342028123843992452020346,
    6602636145842555684279901/3301318088093781501030919,
    15439435113092135835653951/7719717565415816299282942,
    23671044058913031624025427/11835522032856190136886644,
    80676786210248152469616935/40338393108020809454100176,
    107813211878391255309400433/53906605940163397093045119,
    227817574811642039822209913/113908787406332262648838188,
    385874010557864641039530143/192937005279148804350896468,
    969183587586248510288634930/484591793793260188486787761,
    703417373138636737768996372/351708686569343033425846985,
    17596495512106320506353751095/8798247756053314503522305509,
    7309265907354593363074790468/3654632953677312699738153919,
    21703606318964432983093074563/10851803159482228382368666725,
    41603845431129054791037206804/20801922715564533093925571489,
    28089083794122202071062757813/14044541897061101997359721701,
    132288563174589744052621014497/66144281587294873158769031185,
    184609183354695084072190932315/92304591677347542431182989731,
    372232326534605900685012943099/186116163267302950541662799274,
    1020981319600562189094387443910/510490659800281094683758224681,
    985729551024854396050390169431/492864775512427198058157408162,
    2522677214017153900911954378929/1261338607008576950477066468515,
    17585031020492686261494214187519/8792515510246343130783859281499,
    19984859105130855087361410433098/9992429552565427543691147155675,
    37275052215113977168629148894921/18637526107556988584319443431326,
    54026312126067552648668700926281/27013156063033776324336114734593,
    138321544879864976650065719541874/69160772439932488325033989020479,
    164278999915358475192998780133752/82139499957679237596499725358073,
    108096954993172736139431314877339/54048477496586368069715712594772,
    1729551279890763778230902141159474/864775639945381889115451291204147,
    4052211536674980327718235295781011/2026105768337490163859117777117200,
    3577152368190301963483465261487125/1788576184095150981741732659262778,
    11985949215976991304446528193968253/5992974607988495652223264120873930,
    13103893012144716975476117889875687/6551946506072358487738058951467352,
    19239805253936784302490236790645803/9619902626968392151245118397719641,
    53074095248241919808496044376582275/26537047624120959904248022189944023,
    161856378543377967051854424241128083/80928189271688983525927212121824214,
    360804004963449259389838863381050318/180402002481724629694919431691227441,
    809139260253181556247937494933669365/404569630126590778123968747467228417,
    798460256594864446731137704231478963/399230128297432223365568852115836616,
    4342426284279454383528727593837520211/2171213142139727191764363796918892172,
    2156244247182124608156094832139018799/1078122123591062304078047416069525794,
    11788880225192751052332392215923062485/5894440112596375526166196107961553651,
    6327806472928505239416025774733825668/3163903236464252619708012887366915841,
    12958640592049795565122675996278989561/6479320296024897782561337998139496320,
    52743645306777537519362577325549958199/26371822653388768759681288662774980666,
    107002428844519000470178276885156574133/53501214422259500235089138442578287861,
    328886005334569413654091066272564325309/164443002667284706827045533136282163265,
    563496742964716800462210082426047968995/281748371482358400231105041213023984759,
    1047263545242265258220398088179959132277/523631772621132629110199044089979566260,
    2706508256840092930709506170275779157059/1353254128420046465354753085137889578608,
    3654648092038851600703282217187676314123/1827324046019425800351641108593838157088,
    7998852427858618597765674286674914197021/3999426213929309298882837143337457098525,
    19859219820890363415142363746227373178856/9929609910445181707571181873113686589437,
    13239479880593575610094909164151582119245/6619739940296787805047454582075791059624,
    35305279681582868293586424437737552317992/17652639840791434146793212218868776158997,
    70610559363165736587172848875475104635987/35305279681582868293586424437737552317994,
    282442237452662946348691395501900418543951/141221118726331473174345697750950209271976,
    1129768949810651785394765582007601674175807/564884474905325892697382791003800837087904,
    4519075799242607141579062328030406696703231/2259537899621303570789531164015203348351616,
    18076303196970428566316249312121626786812927/9038151598485214283158124656060813393406464]

end AvgSens
