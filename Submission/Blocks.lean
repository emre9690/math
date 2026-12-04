import Submission.Execution
import Mathlib.Data.Nat.Sqrt

namespace BlockedSSSP

open Frontier.RAM Code
open scoped Code

def blockWidth (n : ℕ) : ℕ := Nat.sqrt (n - 1) + 1

theorem blockWidth_pos (n : ℕ) : 0 < blockWidth n := by
  simp [blockWidth]

theorem blockWidth_le {n : ℕ} (hn : 0 < n) : blockWidth n ≤ n := by
  have := Nat.sqrt_le_self (n - 1)
  unfold blockWidth
  omega

theorem blockWidth_sq (n : ℕ) : n ≤ blockWidth n * blockWidth n := by
  have h := Nat.lt_succ_sqrt (n - 1)
  change n - 1 < blockWidth n * blockWidth n at h
  omega

theorem lt_blockWidth_iff {n i : ℕ} (hn : 0 < n) :
    i < blockWidth n ↔ i * i < n := by
  unfold blockWidth
  rw [Nat.lt_succ_iff, Nat.le_sqrt]
  omega

theorem block_index_lt {n i : ℕ} (hi : i < n) : i / blockWidth n < blockWidth n :=
  (Nat.div_lt_iff_lt_mul (blockWidth_pos n)).2 (hi.trans_le (blockWidth_sq n))

theorem block_range_iff {width i b : ℕ} (hw : 0 < width) :
    i / width = b ↔ b * width ≤ i ∧ i < (b + 1) * width := by
  rw [← Nat.le_div_iff_mul_le hw, ← Nat.div_lt_iff_lt_mul hw]
  omega

private theorem widthLoop {s : Memory} {n i : ℕ} (hn : 0 < n) (hreg : s.w "n" = n)
    (hcap : n * n + 1 < s.cap) (hi : i ≤ blockWidth n) :
    Runs (.while (width *ʷ width <ʷ Code.n) widthBody)
      ((s.setW "width" i).charge 0)
      ((s.setW "width" (blockWidth n)).charge (2 * (blockWidth n - i) + 1)) := by
  let b := blockWidth n
  have hle : b ≤ n := blockWidth_le hn
  have hmul : ∀ j ≤ b, j * j < s.cap := fun j hj =>
    lt_of_le_of_lt (Nat.mul_le_mul (hj.trans hle) (hj.trans hle)) (by omega)
  have hword : ∀ j ≤ b, j < s.cap := fun j hj =>
    lt_of_le_of_lt (hj.trans hle) ((Nat.le_mul_self n).trans_lt (by omega))
  have htest (j c : ℕ) (hj : j ≤ b) :
      evalW ((s.setW "width" j).charge c) (width *ʷ width <ʷ Code.n) =
        some (if j < b then 1 else 0) := by
    have h1 : 1 < s.cap := by omega
    have h0 : 0 < s.cap := by omega
    by_cases ht : j < b
    · have ht' := (lt_blockWidth_iff hn).mp ht
      simp [width, Code.n, word, evalW, State.charge, State.setW, hreg,
        fit, hmul j hj, ht, ht', h1]
    · have ht' : ¬ j * j < n := fun he => ht ((lt_blockWidth_iff hn).mpr he)
      simp [width, Code.n, word, evalW, State.charge, State.setW, hreg,
        fit, hmul j hj, ht, ht', h0]
  have scheme : ∀ k j c, j + k = b →
      Runs (.while (width *ʷ width <ʷ Code.n) widthBody)
        ((s.setW "width" j).charge c) ((s.setW "width" b).charge (c + 2 * k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro j c he
      have he' : j = b := by omega
      subst j
      have hrun := Runs.loopStop (b := widthBody) (by simpa using htest b c le_rfl)
      simpa [charge_add] using hrun
    | succ k ih =>
      intro j c he
      have hj : j < b := by omega
      have hj' : j + 1 ≤ b := by omega
      have ht := htest j c hj.le
      rw [ite_eq_left hj] at ht
      have hb : Runs widthBody (((s.setW "width" j).charge c).charge 1)
          ((s.setW "width" (j + 1)).charge (c + 2)) := by
        refine ⟨1, ?_⟩
        simp [widthBody, inc, one, word, num, exec, evalW, fit, State.charge,
          State.setW, hword _ hj', show 1 < s.cap by omega, Nat.add_assoc]
        funext x
        by_cases hx : x = "width" <;> simp [hx]
      have hr := Runs.loopStep ht (by decide) hb (ih (j + 1) (c + 2) (by omega))
      simpa [show c + 2 + 2 * k + 1 = c + 2 * (k + 1) + 1 by omega] using hr
  simpa using scheme (b - i) i 0 (by omega)

theorem run_chooseWidth {s : Memory} (hn : 0 < s.w "n")
    (hcap : s.w "n" * s.w "n" + 1 < s.cap) :
    Runs chooseWidth s
      ((s.setW "width" (blockWidth (s.w "n"))).charge (2 * blockWidth (s.w "n"))) := by
  let n := s.w "n"
  let t := s.charge 1
  have h1 : 1 < s.cap := by omega
  have hi : Runs (.wset "width" one) s (t.setW "width" 1) := by
    exact ⟨1, by simp [t, one, num, exec, evalW, fit, h1, State.charge, State.setW]⟩
  have hr := widthLoop (s := t) hn (n := n) rfl hcap (blockWidth_pos n)
  have he : 1 + (2 * (blockWidth n - 1) + 1) = 2 * blockWidth n := by
    have := blockWidth_pos n
    omega
  have hz (r : Memory) : r.charge 0 = r := by cases r; simp [State.charge]
  rw [hz] at hr
  have := Runs.seq hi hr
  simpa [chooseWidth, t, State.setW, State.charge, Nat.add_assoc, he] using this

end BlockedSSSP
