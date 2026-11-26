import Submission.Fast.HL.IniBase
import Submission.Fast.Alias.Balance
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Init routine, part 2: binomials and the balance table

Registers (all scratch of the init routine): 2210 `m`, 2211 `h`, 2212 `h + 1`, 2213 `N = n - m`, 2214 `2^N`,
2290 loop counter, 2291 `kk`, 2292 `l`, 2293–2296 temporaries. Array 2250 holds `C(m, j)`; the table goes to
array 1452 (`zaBal`).

* `iniBinC`: `arr 2250 j := m.choose j` for `j ≤ m` (cost `≤ 25 m + 10`).
* `iniBalC`: `arr 1452 k := bal n m h k` for `k ≤ h`, counting the `l < N` with `4^l C(m,k) < 2^N C(m,h-k)`
  (`ini_bal_iff`: these are exactly the `l < bal n m h k`); cost `≤ (h + 1)(20 N + 29) + 3`.
-/

namespace SS.Fast.Impl.HL


/-- The count that the table loop makes is the balance point. -/
theorem ini_bal_iff (n m h k l : ℕ) (hl : l < n - m) :
    4 ^ l * m.choose k < 2 ^ (n - m) * m.choose (h - k) ↔ l < bal n m h k := by
  have hex : ∃ l, 2 ^ (n - m) * m.choose (h - k) ≤ 4 ^ l * m.choose k ∨ l = n - m := ⟨n - m, Or.inr rfl⟩
  have hb : bal n m h k = Nat.find hex := rfl
  constructor
  · intro H
    by_contra hc
    push_neg at hc
    rcases Nat.find_spec hex with hs | hs
    · rw [← hb] at hs
      have h4 : 4 ^ bal n m h k ≤ 4 ^ l := Nat.pow_le_pow_right (by norm_num) hc
      have := Nat.mul_le_mul_right (m.choose k) h4
      omega
    · rw [← hb] at hs; omega
  · intro H
    rw [hb] at H
    have := Nat.find_min hex H
    push_neg at this
    exact this.1

section
variable {E : Env}

/-! ## Binomials -/

def iniBinC : Cm :=
  .seq (.sto 2250 (.k 0) (.k 1)) (.rep 2290 2210 (.sto 2250 (.bin .add (.r 2290) (.k 1))
    (.bin .div (.bin .mul (.ld 2250 (.r 2290)) (.bin .sub (.r 2210) (.r 2290))) (.bin .add (.r 2290) (.k 1)))))

theorem ini_den_sto {σ : St} {a : ℕ} {i v : Ex} {x y : ℕ} (hsi : sf E σ i = true) (hsv : sf E σ v = true)
    (hi : ev E σ i = x) (hv : ev E σ v = y) (hA : E.A * (x + 1) ≤ 2 ^ (E.w - 1)) :
    den E (.sto a i v) σ = (.ok (σ.setA a x y), ecost i + ecost v + 3) := by
  simp only [den, hsi, hsv, hi, hv, Bool.true_and, decide_eq_true_eq, hA, if_true]

theorem iniBinC_den (σ : St) (M : ℕ) (hM : σ.reg 2210 = M) (hMw : 2 ^ M * (M + 1) < 2 ^ E.w)
    (hA : E.A * (M + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E iniBinC σ = (.ok τ, c) ∧ c ≤ 25 * M + 10 ∧ (∀ j ≤ M, τ.arr 2250 j = M.choose j) ∧
      (∀ b, b ≠ 2250 → τ.arr b = σ.arr b) ∧ (∀ y, y ≠ 2290 → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos := by
  have hM1 : M + 1 ≤ 2 ^ M * (M + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hMw' : M + 1 < 2 ^ E.w := by omega
  have hCw : ∀ j, M.choose j < 2 ^ E.w := fun j =>
    lt_of_le_of_lt (Nat.choose_le_two_pow M j) (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hMw)
  have hA0 : E.A * (0 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
  have h1 : den E (.sto 2250 (.k 0) (.k 1)) σ = (.ok (σ.setA 2250 0 1), cc 0 + cc 1 + 3) :=
    ini_den_sto rfl rfl (ev_k (by omega)) (ev_k (by omega)) hA0
  set σ1 := σ.setA 2250 0 1
  have hN : σ1.reg 2210 = M := by simp [σ1, hM]
  let I : ℕ → St → Prop := fun k τ => (∀ j ≤ k, τ.arr 2250 j = M.choose j) ∧
    (∀ b, b ≠ 2250 → τ.arr b = σ.arr b) ∧ (∀ y, y ≠ 2290 → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos
  have hI0 : I 0 σ1 := ⟨fun j hj => by simp [σ1, St.setA_arr, show j = 0 by omega],
    fun b hb => by funext k; simp [σ1, St.setA_arr, hb], fun y _ => rfl, rfl⟩
  obtain ⟨τ, c', hd, hc, hI⟩ := rep_inv (s := .sto 2250 (.bin .add (.r 2290) (.k 1))
      (.bin .div (.bin .mul (.ld 2250 (.r 2290)) (.bin .sub (.r 2210) (.r 2290))) (.bin .add (.r 2290) (.k 1))))
      (c := 2290) (by rw [hN]; exact lt_of_le_of_lt (by omega) hMw') 22 I hI0 (by
    intro k hk τ ⟨hb, ho, hr, hpo⟩
    rw [hN] at hk
    have hik : (τ.set 2290 k).reg 2290 = k := by simp
    have hmk : (τ.set 2290 k).reg 2210 = M := by simp [hr 2210 (by norm_num), hM]
    have eI : ev E (τ.set 2290 k) (.r 2290) = k := ev_r' hik (by omega)
    have e1 : ev E (τ.set 2290 k) (.bin .add (.r 2290) (.k 1)) = k + 1 :=
      ev_add eI (ev_k (by omega)) (by omega)
    have eL : ev E (τ.set 2290 k) (.ld 2250 (.r 2290)) = M.choose k := by
      rw [ev_ld eI]; simp only [St.set_arr]; exact hb k le_rfl
    have eS : ev E (τ.set 2290 k) (.bin .sub (.r 2210) (.r 2290)) = M - k :=
      ev_sub (ev_r' hmk (by omega)) eI (by omega) (by omega)
    have hmul : M.choose k * (M - k) < 2 ^ E.w :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.choose_le_two_pow M k) (by omega)) hMw
    have eM := ev_mul eL eS hmul
    have hdiv : M.choose k * (M - k) / (k + 1) = M.choose (k + 1) := by
      rw [← Nat.choose_succ_right_eq]; exact Nat.mul_div_cancel _ (by omega)
    have eV : ev E (τ.set 2290 k) (.bin .div (.bin .mul (.ld 2250 (.r 2290)) (.bin .sub (.r 2210) (.r 2290)))
        (.bin .add (.r 2290) (.k 1))) = M.choose (k + 1) := by rw [ev_div eM e1, hdiv]
    have hsv : sf E (τ.set 2290 k) (.bin .div (.bin .mul (.ld 2250 (.r 2290)) (.bin .sub (.r 2210) (.r 2290)))
        (.bin .add (.r 2290) (.k 1))) = true := by
      simp only [sf, eI, Bool.true_and, Bool.and_true, decide_eq_true_eq]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) hA
    rw [ini_den_sto rfl hsv e1 eV (le_trans (Nat.mul_le_mul_left _ (by omega)) hA)]
    refine ⟨_, _, rfl, by simp, ⟨fun j hj => ?_, fun b hb' => ?_, fun y hy => ?_, hpo⟩⟩
    · simp only [St.setA_arr, St.set_arr, true_and]
      by_cases hjk : j = k + 1
      · rw [if_pos hjk, hjk]
      · rw [if_neg hjk]; exact hb j (by omega)
    · funext i; simp only [St.setA_arr, St.set_arr, hb', false_and, if_false]; rw [ho b hb']
    · simp only [St.setA, St.set_reg, if_neg hy]; exact hr y hy)
  refine ⟨τ.set 2290 (σ1.reg 2210), _, den_seq h1 hd, ?_, fun j hj => ?_, fun b hb => ?_, fun y hy => ?_, ?_⟩
  · rw [hN] at hc; simp at hc ⊢; omega
  · simp only [St.set_arr]; exact hI.1 j (by rw [hN]; exact hj)
  · simp only [St.set_arr]; exact hI.2.1 b hb
  · simp only [St.set_reg, if_neg hy]; exact hI.2.2.1 y hy
  · exact hI.2.2.2

/-! ## The balance table -/

def iniBalI : Cm :=
  .ite (.bin .mul (.bin .shl (.k 1) (.bin .add (.r 2292) (.r 2292))) (.r 2293)) (.r 2295)
    (.asg 2296 (.bin .add (.r 2296) (.k 1))) .skip

def iniBalB : Cm :=
  .seq (.asg 2293 (.ld 2250 (.r 2291))) (.seq (.asg 2294 (.ld 2250 (.bin .sub (.r 2211) (.r 2291))))
    (.seq (.asg 2295 (.bin .mul (.r 2214) (.r 2294))) (.seq (.asg 2296 (.k 0))
      (.seq (.rep 2292 2213 iniBalI) (.sto 1452 (.r 2291) (.r 2296))))))

def iniBalC : Cm := .rep 2291 2212 iniBalB

/-- The scratch registers of the table loop. -/
def iniBalW : List ℕ := [2291, 2292, 2293, 2294, 2295, 2296]

theorem iniBalC_den (σ : St) (n m h : ℕ) (hm : σ.reg 2210 = m) (hh : σ.reg 2211 = h) (hh1 : σ.reg 2212 = h + 1)
    (hN : σ.reg 2213 = n - m) (hP : σ.reg 2214 = 2 ^ (n - m)) (hB : ∀ j ≤ m, σ.arr 2250 j = m.choose j)
    (hhm : h ≤ m) (hw : 4 ^ (n - m) * 2 ^ m < 2 ^ E.w) (hhw : h + 1 < 2 ^ E.w)
    (hA : E.A * (m + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E iniBalC σ = (.ok τ, c) ∧ c ≤ (h + 1) * (20 * (n - m) + 29) + 3 ∧
      (∀ k ≤ h, τ.arr 1452 k = bal n m h k) ∧ (∀ b, b ≠ 1452 → τ.arr b = σ.arr b) ∧
      (∀ y, y ∉ iniBalW → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos := by
  set N := n - m with hNdef
  have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h4 : 2 ^ (N + N) = 4 ^ N := by rw [← two_mul, pow_mul]; norm_num
  have hNN : N + N < 2 ^ (N + N) := Nat.lt_two_pow_self
  have hw4 : 4 ^ N < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hw
  have hNw : N + N < 2 ^ E.w := by omega
  have hCw : ∀ j, m.choose j < 2 ^ E.w := fun j =>
    lt_of_le_of_lt (le_trans (Nat.choose_le_two_pow m j) (Nat.le_mul_of_pos_left _ (by positivity))) hw
  have hT : ∀ j, 2 ^ N * m.choose j < 2 ^ E.w := fun j => lt_of_le_of_lt (Nat.mul_le_mul
    (by rw [← h4]; exact Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.choose_le_two_pow m j)) hw
  have hL : ∀ l ≤ N, ∀ j, 4 ^ l * m.choose j < 2 ^ E.w := fun l hl j => lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hl) (Nat.choose_le_two_pow m j)) hw
  have hbN : ∀ k, bal n m h k ≤ N := fun k => bal_le n m h k
  have hAk : ∀ k ≤ m, E.A * (k + 1) ≤ 2 ^ (E.w - 1) := fun k hk =>
    le_trans (Nat.mul_le_mul_left _ (by omega)) hA
  let I : ℕ → St → Prop := fun k τ => (∀ j < k, τ.arr 1452 j = bal n m h j) ∧
    (∀ b, b ≠ 1452 → τ.arr b = σ.arr b) ∧ (∀ y, y ∉ iniBalW → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos
  have hI0 : I 0 σ := ⟨fun j hj => by omega, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  obtain ⟨τ, c', hd, hc, hI⟩ := rep_inv (s := iniBalB) (c := 2291) (by rw [hh1]; exact hhw)
      (20 * N + 26) I hI0 (by
    intro k hk τ ⟨hb, ho, hr, hpo⟩
    rw [hh1] at hk
    have rg : ∀ y, y ∉ iniBalW → (τ.set 2291 k).reg y = σ.reg y := fun y hy => by
      simp only [St.set_reg]; rw [if_neg (by rintro rfl; simp [iniBalW] at hy)]; exact hr y hy
    have hB' : ∀ j ≤ m, (τ.set 2291 k).arr 2250 j = m.choose j := fun j hj => by
      simp only [St.set_arr]; rw [ho 2250 (by norm_num)]; exact hB j hj
    have eK : ev E (τ.set 2291 k) (.r 2291) = k := ev_r' (by simp) (by omega)
    -- C(m, k)
    have e1 : ev E (τ.set 2291 k) (.ld 2250 (.r 2291)) = m.choose k := by rw [ev_ld eK, hB' k (by omega)]
    have d1 : den E (.asg 2293 (.ld 2250 (.r 2291))) (τ.set 2291 k) =
        (.ok ((τ.set 2291 k).set 2293 (m.choose k)), 5) := by
      rw [den_asg_eq (by simp only [sf, eK, Bool.true_and, decide_eq_true_eq]; exact hAk k (by omega)) e1 (hCw k)]
      rfl
    set ρ1 := (τ.set 2291 k).set 2293 (m.choose k)
    -- C(m, h - k)
    have eS : ev E ρ1 (.bin .sub (.r 2211) (.r 2291)) = h - k :=
      ev_sub (ev_r' (by simp [ρ1, hr 2211 (by simp [iniBalW]), hh]) (by omega))
        (ev_r' (by simp [ρ1]) (by omega)) (by omega) (by omega)
    have e2 : ev E ρ1 (.ld 2250 (.bin .sub (.r 2211) (.r 2291))) = m.choose (h - k) := by
      rw [ev_ld eS]; simp only [ρ1, St.set_arr]; exact hB' (h - k) (by omega)
    have d2 : den E (.asg 2294 (.ld 2250 (.bin .sub (.r 2211) (.r 2291)))) ρ1 =
        (.ok (ρ1.set 2294 (m.choose (h - k))), 7) := by
      rw [den_asg_eq (by simp only [sf, eS, Bool.true_and, decide_eq_true_eq]; exact hAk _ (by omega)) e2
        (hCw _)]
      rfl
    set ρ2 := ρ1.set 2294 (m.choose (h - k))
    -- the target 2^N C(m, h - k)
    have e3 : ev E ρ2 (.bin .mul (.r 2214) (.r 2294)) = 2 ^ N * m.choose (h - k) :=
      ev_mul (ev_r' (by simp [ρ2, ρ1, hr 2214 (by simp [iniBalW]), hP]) (by
        have := hT 0; simp at this; omega)) (ev_r' (by simp [ρ2]) (hCw _)) (hT _)
    have d3 : den E (.asg 2295 (.bin .mul (.r 2214) (.r 2294))) ρ2 =
        (.ok (ρ2.set 2295 (2 ^ N * m.choose (h - k))), 4) := by
      rw [den_asg_eq rfl e3 (hT _)]; rfl
    set ρ3 := ρ2.set 2295 (2 ^ N * m.choose (h - k))
    have d4 : den E (.asg 2296 (.k 0)) ρ3 = (.ok (ρ3.set 2296 0), 2) := by
      rw [den_asg_eq rfl (ev_k (by positivity)) (by positivity)]; simp
    set ρ4 := ρ3.set 2296 0
    have hN4 : ρ4.reg 2213 = N := by simp [ρ4, ρ3, ρ2, ρ1, hr 2213 (by simp [iniBalW]), hN]
    -- the counting loop
    let J : ℕ → St → Prop := fun l ρ => ρ.reg 2296 = min l (bal n m h k) ∧
      (∀ y, y ≠ 2296 → y ≠ 2292 → ρ.reg y = ρ4.reg y) ∧ ρ.arr = ρ4.arr ∧ ρ.pos = ρ4.pos
    have hJ0 : J 0 ρ4 := ⟨by simp [ρ4], fun _ _ _ => rfl, rfl, rfl⟩
    obtain ⟨ρ5, c5, hd5, hc5, hJ⟩ := rep_inv (s := iniBalI) (c := 2292)
      (by rw [hN4]; exact lt_of_le_of_lt (Nat.le_add_right N N) hNw) 17 J hJ0 (by
      intro l hl ρ ⟨hcn, hrr, har, hpp⟩
      rw [hN4] at hl
      have eL : ev E (ρ.set 2292 l) (.bin .add (.r 2292) (.r 2292)) = l + l :=
        ev_add (ev_r' (by simp) (by omega)) (ev_r' (by simp) (by omega)) (by omega)
      have eSh : ev E (ρ.set 2292 l) (.bin .shl (.k 1) (.bin .add (.r 2292) (.r 2292))) = 1 * 2 ^ (l + l) :=
        ev_shl (ev_k (by omega)) eL (by
          rw [one_mul]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (show l + l ≤ N + N by omega))
            (by rw [h4]; exact hw4))
      have h4l : 1 * 2 ^ (l + l) = 4 ^ l := by rw [one_mul, ← two_mul, pow_mul]; norm_num
      have eA : ev E (ρ.set 2292 l) (.bin .mul (.bin .shl (.k 1) (.bin .add (.r 2292) (.r 2292))) (.r 2293)) =
          4 ^ l * m.choose k := by
        rw [h4l] at eSh
        exact ev_mul eSh (ev_r' (by simp [hrr 2293 (by norm_num) (by norm_num), ρ4, ρ3, ρ2, ρ1]) (hCw k))
          (hL l (by omega) k)
      have eB : ev E (ρ.set 2292 l) (.r 2295) = 2 ^ N * m.choose (h - k) :=
        ev_r' (by simp [hrr 2295 (by norm_num) (by norm_num), ρ4, ρ3]) (hT _)
      have hcn' : (ρ.set 2292 l).reg 2296 = min l (bal n m h k) := by simp [hcn]
      by_cases hlt : l < bal n m h k
      · have hcond := (ini_bal_iff n m h k l (by omega)).2 hlt
        have eC : ev E (ρ.set 2292 l) (.bin .add (.r 2296) (.k 1)) = min l (bal n m h k) + 1 :=
          ev_add (ev_r' hcn' (by have := hbN k; omega)) (ev_k (by omega)) (by have := hbN k; omega)
        rw [iniBalI, den_ite_lt rfl rfl eA eB hcond, den_asg_eq rfl eC (by have := hbN k; omega)]
        refine ⟨_, _, rfl, by simp, ?_, fun y h1 h2 => ?_, by simp [har], by simp [hpp]⟩
        · simp only [St.set_reg, if_true]; omega
        · simp [St.set_reg, h1, h2, hrr y h1 h2]
      · have hcond : ¬ 4 ^ l * m.choose k < 2 ^ N * m.choose (h - k) :=
          fun h' => hlt ((ini_bal_iff n m h k l (by omega)).1 h')
        rw [iniBalI, den_ite_ge rfl rfl eA eB hcond]
        refine ⟨_, _, rfl, by simp [den], ?_, fun y h1 h2 => ?_, by simp [har], by simp [hpp]⟩
        · simp only [St.set_reg, show (2296 : ℕ) ≠ 2292 by norm_num, if_false]; rw [hcn]; omega
        · simp [St.set_reg, h2, hrr y h1 h2])
    set ρ6 := ρ5.set 2292 (ρ4.reg 2213)
    have hcnt : ρ6.reg 2296 = bal n m h k := by
      simp only [ρ6, St.set_reg, show (2296 : ℕ) ≠ 2292 by norm_num, if_false]; rw [hJ.1, hN4]
      exact min_eq_right (hbN k)
    have hk6 : ρ6.reg 2291 = k := by
      simp only [ρ6, St.set_reg, show (2291 : ℕ) ≠ 2292 by norm_num, if_false]
      rw [hJ.2.1 2291 (by norm_num) (by norm_num)]; simp [ρ4, ρ3, ρ2, ρ1]
    have d6 : den E (.sto 1452 (.r 2291) (.r 2296)) ρ6 = (.ok (ρ6.setA 1452 k (bal n m h k)), 5) := by
      rw [ini_den_sto rfl rfl (ev_r' hk6 (by omega)) (ev_r' hcnt (by have := hbN k; omega))
        (hAk k (by omega))]; rfl
    have hd' : den E iniBalB (τ.set 2291 k) = (.ok (ρ6.setA 1452 k (bal n m h k)), 5 + (7 + (4 + (2 + (c5 + 5))))) :=
      den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq hd5 d6))))
    have har6 : ρ6.arr = (τ.set 2291 k).arr := by
      simp only [ρ6, St.set_arr]; rw [hJ.2.2.1]; rfl
    refine ⟨_, _, hd', by rw [hN4] at hc5; omega, fun j hj => ?_, fun b hb' => ?_, fun y hy => ?_, ?_⟩
    · simp only [St.setA_arr, true_and]
      by_cases hjk : j = k
      · rw [if_pos hjk, hjk]
      · rw [if_neg hjk, har6]; exact hb j (by omega)
    · funext i; simp only [St.setA_arr, hb', false_and, if_false]; rw [har6]; exact congrFun (ho b hb') i
    · simp only [St.setA, ρ6, St.set_reg]
      have h92 : y ≠ 2292 := by rintro rfl; simp [iniBalW] at hy
      have h96 : y ≠ 2296 := by rintro rfl; simp [iniBalW] at hy
      rw [if_neg h92, hJ.2.1 y h96 h92]
      simp only [ρ4, ρ3, ρ2, ρ1, St.set_reg]
      have h93 : y ≠ 2293 := by rintro rfl; simp [iniBalW] at hy
      have h94 : y ≠ 2294 := by rintro rfl; simp [iniBalW] at hy
      have h95 : y ≠ 2295 := by rintro rfl; simp [iniBalW] at hy
      have h91 : y ≠ 2291 := by rintro rfl; simp [iniBalW] at hy
      rw [if_neg h96, if_neg h95, if_neg h94, if_neg h93, if_neg h91]; exact hr y hy
    · simp only [St.setA, ρ6, St.set_pos]; rw [hJ.2.2.2]; simpa [ρ4, ρ3, ρ2, ρ1] using hpo)
  refine ⟨τ.set 2291 (σ.reg 2212), _, hd, ?_, fun k hk => ?_, fun b hb => ?_, fun y hy => ?_, hI.2.2.2⟩
  · rw [hh1] at hc; omega
  · simp only [St.set_arr]; exact hI.1 k (by rw [hh1]; omega)
  · simp only [St.set_arr]; exact hI.2.1 b hb
  · simp only [St.set_reg]; rw [if_neg (by rintro rfl; simp [iniBalW] at hy)]; exact hI.2.2.1 y hy

end

end SS.Fast.Impl.HL
