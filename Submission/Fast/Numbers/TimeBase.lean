import Submission.Fast.Numbers.Par

/-!
# Exponential growth rates with slack

`tmE f a`: for every `ε > 0`, eventually `f n ≤ 2^((a+ε) n)`. Closed under sums, products, logarithms and
polynomial factors; it turns into the `BigO` form `T n ^ den ≤ K 2^(num n)` for every rate below `num/den`.
-/

open Filter Topology

namespace SS.Fast.Numbers

/-- `f n ≤ 2^((a+ε)n)` eventually, for every `ε > 0`. -/
def tmE (f : ℕ → ℝ) (a : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n : ℕ in atTop, f n ≤ (2 : ℝ) ^ ((a + ε) * n)

theorem tm_two_rpow_eq (x : ℝ) : (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := Real.rpow_def_of_pos (by norm_num) x

/-- `n^k ≤ 2^(ε n)` eventually. -/
theorem tm_pow_ev (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k ≤ (2 : ℝ) ^ (ε * n) := by
  have hb : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos (by norm_num))
  have h := (isLittleO_pow_exp_pos_mul_atTop k hb).bound one_pos
  have h' := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h'] with n hn
  simp only [Real.norm_eq_abs, one_mul] at hn
  rw [tm_two_rpow_eq]
  have e : Real.log 2 * (ε * n) = ε * Real.log 2 * n := by ring
  rw [e]
  calc (n : ℝ) ^ k ≤ |(n : ℝ) ^ k| := le_abs_self _
    _ ≤ |Real.exp (ε * Real.log 2 * n)| := hn
    _ = _ := abs_of_pos (Real.exp_pos _)

/-- `c n^k ≤ 2^(ε n)` eventually. -/
theorem tm_cpow_ev (c : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ k ≤ (2 : ℝ) ^ (ε * n) := by
  have h1 := tm_pow_ev (k + 1) hε
  have h2 : ∀ᶠ n : ℕ in atTop, (⌈|c|⌉₊ + 1 : ℕ) ≤ n := eventually_ge_atTop _
  filter_upwards [h1, h2] with n hn hn2
  have hc : c ≤ n := by
    have : (((⌈|c|⌉₊ + 1 : ℕ)) : ℝ) ≤ n := by exact_mod_cast hn2
    push_cast at this
    have := Nat.le_ceil |c|
    have := le_abs_self c
    linarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  calc c * (n : ℝ) ^ k ≤ n * (n : ℝ) ^ k := by
        rcases le_or_gt 0 c with h | h
        · exact mul_le_mul_of_nonneg_right hc (by positivity)
        · nlinarith [pow_nonneg hn0 k]
    _ = (n : ℝ) ^ (k + 1) := by ring
    _ ≤ _ := hn

theorem tmE_poly (c : ℝ) (k : ℕ) : tmE (fun n => c * (n : ℝ) ^ k) 0 := by
  intro ε hε
  simpa using tm_cpow_ev c k hε

theorem tmE_const (c : ℝ) : tmE (fun _ => c) 0 := by
  intro ε hε
  filter_upwards [tm_cpow_ev c 0 hε] with n hn
  simpa using hn

theorem tmE_mono_ev {f g : ℕ → ℝ} {a : ℝ} (h : ∀ᶠ n in atTop, f n ≤ g n) (hg : tmE g a) : tmE f a := by
  intro ε hε
  filter_upwards [h, hg ε hε] with n h1 h2
  exact h1.trans h2

theorem tmE_mono {f g : ℕ → ℝ} {a : ℝ} (h : ∀ n, f n ≤ g n) (hg : tmE g a) : tmE f a :=
  tmE_mono_ev (Eventually.of_forall h) hg

theorem tmE_le_exp {f : ℕ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : tmE f a) : tmE f b := by
  intro ε hε
  filter_upwards [hf ε hε] with n hn
  refine hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem tmE_add {f g : ℕ → ℝ} {a b : ℝ} (hf : tmE f a) (hg : tmE g b) :
    tmE (fun n => f n + g n) (max a b) := by
  intro ε hε
  have h2 := tm_cpow_ev 2 0 (half_pos hε)
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε), h2] with n h1 h3 h4
  simp only [pow_zero, mul_one] at h4
  have hn : (0 : ℝ) ≤ n := by positivity
  have e1 : (2 : ℝ) ^ ((a + ε / 2) * n) ≤ (2 : ℝ) ^ ((max a b + ε / 2) * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [le_max_left a b])
  have e2 : (2 : ℝ) ^ ((b + ε / 2) * n) ≤ (2 : ℝ) ^ ((max a b + ε / 2) * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [le_max_right a b])
  have e3 : (2 : ℝ) ^ ((max a b + ε) * n) = (2 : ℝ) ^ ((max a b + ε / 2) * n) * (2 : ℝ) ^ (ε / 2 * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [e3]
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ ((max a b + ε / 2) * n) := by positivity
  nlinarith

theorem tmE_add3 {f g k : ℕ → ℝ} {a b c : ℝ} (hf : tmE f a) (hg : tmE g b) (hk : tmE k c) :
    tmE (fun n => f n + g n + k n) (max (max a b) c) := tmE_add (tmE_add hf hg) hk

theorem tmE_mul {f g : ℕ → ℝ} {a b : ℝ} (hg0 : ∀ n, 0 ≤ g n) (hf : tmE f a) (hg : tmE g b) :
    tmE (fun n => f n * g n) (a + b) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with n h1 h2
  have e : (2 : ℝ) ^ ((a + b + ε) * n) = (2 : ℝ) ^ ((a + ε / 2) * n) * (2 : ℝ) ^ ((b + ε / 2) * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [e]
  exact mul_le_mul h1 h2 (hg0 n) (by positivity)

/-- `2^(r n)` with `r n ≤ a n + b`. -/
theorem tmE_rpow (r : ℕ → ℝ) {a b : ℝ} (h : ∀ᶠ n in atTop, r n ≤ a * n + b) :
    tmE (fun n => (2 : ℝ) ^ (r n)) a := by
  intro ε hε
  have hc := tm_cpow_ev ((2 : ℝ) ^ b) 0 hε
  filter_upwards [h, hc] with n h1 h2
  simp only [pow_zero, mul_one] at h2
  calc (2 : ℝ) ^ (r n) ≤ (2 : ℝ) ^ (a * n + b) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = (2 : ℝ) ^ (a * n) * (2 : ℝ) ^ b := Real.rpow_add (by norm_num) _ _
    _ ≤ (2 : ℝ) ^ (a * n) * (2 : ℝ) ^ (ε * n) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf

/-- `2^(x n)` with a natural exponent `x n ≤ a n + b`. -/
theorem tmE_npow (x : ℕ → ℕ) {a b : ℝ} (h : ∀ᶠ n in atTop, (x n : ℝ) ≤ a * n + b) :
    tmE (fun n => ((2 ^ x n : ℕ) : ℝ)) a := by
  have := tmE_rpow (fun n => (x n : ℝ)) h
  refine tmE_mono (fun n => ?_) this
  push_cast; rw [Real.rpow_natCast]

/-- A logarithm of something of rate `a ≥ 0` has rate `0`. -/
theorem tmE_log {X : ℕ → ℕ} {a : ℝ} (ha : 0 ≤ a) (hX : tmE (fun n => (X n : ℝ)) a) :
    tmE (fun n => (Nat.log 2 (X n) : ℝ)) 0 := by
  intro ε hε
  have hp := tm_cpow_ev (a + 1) 1 hε
  filter_upwards [hX 1 one_pos, hp] with n h1 h2
  simp only [pow_one, zero_add] at h2 ⊢
  refine le_trans ?_ h2
  by_cases h0 : X n = 0
  · rw [h0]; simp; positivity
  · have hpl := Nat.pow_log_le_self 2 h0
    have hpl' : (2 : ℝ) ^ ((Nat.log 2 (X n) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((a + 1) * n) := by
      rw [Real.rpow_natCast]
      calc (2 : ℝ) ^ (Nat.log 2 (X n)) = (((2 ^ Nat.log 2 (X n) : ℕ)) : ℝ) := by push_cast; rfl
        _ ≤ (X n : ℝ) := by exact_mod_cast hpl
        _ ≤ _ := h1
    have := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpl'
    linarith

/-- The `BigO` form: a rate below `num/den` gives `T n ^ den ≤ K 2^(num n)` for all `n`. -/
theorem tm_bigO_of {T : ℕ → ℕ} {a : ℝ} (num den : ℕ) (hden : 0 < den) (hT : tmE (fun n => (T n : ℝ)) a)
    (ha : a < (num : ℝ) / den) : ∃ K : ℕ, ∀ n, T n ^ den ≤ K * 2 ^ (num * n) := by
  have hε : 0 < (num : ℝ) / den - a := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hT _ hε)
  refine ⟨1 + ∑ i ∈ Finset.range N, T i ^ den, fun n => ?_⟩
  by_cases hn : n < N
  · have h1 : T n ^ den ≤ ∑ i ∈ Finset.range N, T i ^ den :=
      Finset.single_le_sum (f := fun i => T i ^ den) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
    have h2 : 1 ≤ 2 ^ (num * n) := Nat.one_le_two_pow
    calc T n ^ den ≤ (1 + ∑ i ∈ Finset.range N, T i ^ den) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  · have h := hN n (by omega)
    rw [show a + ((num : ℝ) / den - a) = (num : ℝ) / den by ring] at h
    have h0 : (0 : ℝ) ≤ T n := by positivity
    have hpow : (T n : ℝ) ^ den ≤ ((2 : ℝ) ^ ((num : ℝ) / den * n)) ^ den := pow_le_pow_left₀ h0 h den
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at hpow
    have e : (num : ℝ) / den * n * (den : ℝ) = ((num * n : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [e, Real.rpow_natCast] at hpow
    have : T n ^ den ≤ 2 ^ (num * n) := by exact_mod_cast hpow
    calc T n ^ den ≤ 1 * 2 ^ (num * n) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end SS.Fast.Numbers
