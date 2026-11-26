import Submission.Fast.HL.TopAll
import Submission.Fast.HL.AlPrime

/-!
# After the tie vector: the prime, the setup, all targets, the verdict

`blkC su qJ qV tg`: load the prime-window constants (`tpSet`), draw the prime `P` (`primeC`); halt `false` if
the draw fails; else keep `P` in `tpP`, run the setup `su`, all targets (`allC`), and halt with their OR.
`blk_den`: this halts with the result of `primeDraw L0 k0 K0 >>= (·.elim false (body u))`, given that
`body u P = allRun Nv n (trun u P)` for `P ≠ 0`.  Registers 1807–1811.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "tpA" => (1807 : ℕ)
scoped notation "tpB" => (1808 : ℕ)
scoped notation "tpR" => (1809 : ℕ)
scoped notation "tpK0" => (1810 : ℕ)
scoped notation "tpP" => (1811 : ℕ)

theorem primeDraw_mem {w : ℕ} (ρ : ℕ → BitVec w) (L k K p v : ℕ)
    (h : (runP (primeDraw (w := w) L k K) ρ p).1 = some v) : v ∈ primeSet L k := by
  rw [runP_primeDraw] at h
  rcases hx : (runP (unifSet (w := w) (primeAcc L k) (L + k) K) ρ p).1 with _ | x
  · rw [hx] at h; simp at h
  · rw [hx] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    have hA := unifSet_acc ρ _ _ K p x hx
    rw [← accSet_prime]
    refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
    simp only [primeAcc, decide_eq_true_eq] at hA
    simp only [accSet, Finset.mem_filter, Finset.mem_range, primeAcc, decide_eq_true_eq]
    exact ⟨Nat.lt_of_lt_of_le hA.1 (Nat.sub_le _ _), hA⟩

def tpSet : Cm :=
  .seq (.asg aqA (.r tpA)) (.seq (.asg aqB (.r tpB)) (.seq (.asg aqR (.r tpR)) (.asg aqK (.r tpK0))))

def blkC (su : Cm) (qJ qV : ℕ) (tg : Cm) : Cm :=
  .seq tpSet (.seq primeC (.ite (.r aqF) (.k 1) (.halt false)
    (.seq (.asg tpP (.r aqV)) (.seq su (.seq (allC qJ qV tg) (.ite (.r tpV) (.k 1) (.halt false) (.halt true)))))))

/-- Registers written before the setup. -/
def tpW : List ℕ := [aqA, aqB, aqR, aqK] ++ wr primeC ++ [tpP]

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

theorem tp_asg_r (σ : St) (x y : ℕ) (h : σ.reg y < 2 ^ E.w) :
    den E (.asg x (.r y)) σ = (.ok (σ.set x (σ.reg y)), 2) :=
  al_asg rfl (by simp [ev, Nat.mod_eq_of_lt h])

include hρ in
theorem blk_den {n Nv : ℕ} (su : Cm) (qJ qV Ct Cs : ℕ) (tg : Cm) (u : Fin n → Fin (Nv + 1))
    (Pre : (Fin n → Fin (Nv + 1)) → ℕ → St → Prop)
    (trun : (Fin n → Fin (Nv + 1)) → ℕ → ℕ → Prog (BitVec E.w) Bool)
    (body : (Fin n → Fin (Nv + 1)) → ℕ → Prog (BitVec E.w) Bool)
    (hbody : ∀ P, P ≠ 0 → body u P = allRun Nv n (trun u P))
    (L0 k0 R K0 : ℕ) (m : St)
    (hSu : ∀ P τ, P ∈ primeSet L0 k0 → τ.reg tpP = P → (∀ y, y ∉ tpW → τ.reg y = m.reg y) → τ.arr = m.arr →
      ∃ τ' c, den E su τ = (.ok τ', c) ∧ c ≤ Cs ∧ τ'.pos = τ.pos ∧ Pre u P τ')
    (hsuN : tpN ∉ wr su)
    (hT : ∀ P, P ∈ primeSet L0 k0 → ∀ j σ, Pre u P σ → σ.reg qJ = j → j ≤ n * Nv → ∃ τ c, den E tg σ = (.ok τ, c) ∧
      c ≤ Ct ∧ τ.pos = (runP (trun u P j) ρw σ.pos).2 ∧
      τ.reg qV = (if (runP (trun u P j) ρw σ.pos).1 then 1 else 0) ∧ Pre u P τ ∧ τ.reg qJ = j)
    (hPs : ∀ P σ y v, (y = tpJ ∨ y = tpV ∨ y = qJ) → Pre u P σ → Pre u P (σ.set y v))
    (hJ : tpJ ∉ wr tg) (hNn : tpN ∉ wr tg) (hV : tpV ∉ wr tg)
    (hjJ : qJ ≠ tpJ) (hjN : qJ ≠ tpN) (hjV : qJ ≠ tpV)
    (hw : 1 ≤ E.w) (hNw : n * Nv + 1 < 2 ^ E.w) (hKw : K0 < 2 ^ E.w) (hBw : 2 ^ (L0 + k0) + 2 < 2 ^ E.w)
    (hRw : (R + 2) * (R + 2) < 2 ^ E.w) (hRB : 2 ^ (L0 + k0) < (R + 2) * (R + 2)) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (hA : m.reg tpA = 2 ^ L0) (hB : m.reg tpB = 2 ^ (L0 + k0)) (hR : m.reg tpR = R) (hK : m.reg tpK0 = K0)
    (hN : m.reg tpN = n * Nv + 1) :
    ∃ c, den E (blkC su qJ qV tg) m =
        (.halt (runP (Prog.bind (primeDraw (w := E.w) L0 k0 K0) fun oP => oP.elim (ret false) fun P => body u P)
          ρw m.pos).1, c) ∧
      c ≤ K0 * (40 * R + 63) + Cs + (n * Nv + 1) * (Ct + 9) + 40 := by
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hAw : 2 ^ L0 < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega : 2 ^ (L0 + k0) < 2 ^ E.w)
  have hRw' : R < 2 ^ E.w := by nlinarith
  -- the constants
  set m1 := m.set aqA (2 ^ L0) with hm1
  set m2 := m1.set aqB (2 ^ (L0 + k0)) with hm2
  set m3 := m2.set aqR R with hm3
  set m4 := m3.set aqK K0 with hm4
  have e1 : den E (.asg aqA (.r tpA)) m = (.ok m1, 2) := by rw [tp_asg_r m _ _ (by rw [hA]; exact hAw), hA]
  have e2 : den E (.asg aqB (.r tpB)) m1 = (.ok m2, 2) := by
    rw [tp_asg_r m1 _ _ (by simp [hm1, hB]; omega)]; simp [hm1, hm2, hB]
  have e3 : den E (.asg aqR (.r tpR)) m2 = (.ok m3, 2) := by
    rw [tp_asg_r m2 _ _ (by simp [hm1, hm2, hR, hRw'])]; simp [hm1, hm2, hm3, hR]
  have e4 : den E (.asg aqK (.r tpK0)) m3 = (.ok m4, 2) := by
    rw [tp_asg_r m3 _ _ (by simp [hm1, hm2, hm3, hK, hKw])]; simp [hm1, hm2, hm3, hm4, hK]
  have eP : den E tpSet m = (.ok m4, 8) := by
    rw [tpSet, den_seq_ok e1, den_seq_ok e2, den_seq_ok e3, e4]; rfl
  have hp4 : m4.pos = m.pos := by simp [hm4, hm3, hm2, hm1]
  obtain ⟨τ, cp, hpd, hcp, hpp, hpF, hpV, hpfr, hpa⟩ := primeC_den ρw hρ m4 L0 k0 R K0 hw (by simp [hm4, hm3, hm2, hm1])
    (by simp [hm4, hm3, hm2, hm1]) (by simp [hm4, hm3, hm2, hm1]) (by simp [hm4, hm3, hm2, hm1]) hKw hBw hRw hRB hρw
  rw [hp4] at hpp hpF hpV
  have hrun : ∀ (f : Option ℕ → Prog (BitVec E.w) Bool), runP (Prog.bind (primeDraw (w := E.w) L0 k0 K0) f) ρw m.pos =
      runP (f (runP (primeDraw (w := E.w) L0 k0 K0) ρw m.pos).1) ρw τ.pos := fun f => by rw [runP_bind, hpp]
  rw [hrun]
  have hfr4 : ∀ y, y ∉ tpW → τ.reg y = m.reg y := fun y hy => by
    have a1 : y ≠ aqA := fun h => hy (by simp [tpW, h])
    have a2 : y ≠ aqB := fun h => hy (by simp [tpW, h])
    have a3 : y ≠ aqR := fun h => hy (by simp [tpW, h])
    have a4 : y ≠ aqK := fun h => hy (by simp [tpW, h])
    have a5 : y ∉ wr primeC := fun h => hy (by simp [tpW, h])
    rw [hpfr y a5]; simp [hm4, hm3, hm2, hm1, a1, a2, a3, a4]
  have harr : τ.arr = m.arr := by rw [hpa]; simp [hm4, hm3, hm2, hm1]
  revert hpF hpV
  rcases hoP : (runP (primeDraw (w := E.w) L0 k0 K0) ρw m.pos).1 with _ | P
  · -- the draw failed
    intro hpF _
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hpF
    have hit : den E (.ite (.r aqF) (.k 1) (.halt false)
        (.seq (.asg tpP (.r aqV)) (.seq su (.seq (allC qJ qV tg) (.ite (.r tpV) (.k 1) (.halt false) (.halt true))))))
        τ = (.halt false, 6) := by
      rw [al_ite_t rfl rfl (by simp only [ev, hpF, Nat.zero_mod, Nat.mod_eq_of_lt h1w]; omega)]; simp [den]
    refine ⟨8 + (cp + 6), ?_, by omega⟩
    rw [blkC, den_seq_ok eP, den_seq_ok hpd, hit]; rfl
  · intro hpF hpV
    simp only [Option.isSome_some, if_true] at hpF
    have hPm := primeDraw_mem ρw L0 k0 K0 m.pos P hoP
    have hP0 : P ≠ 0 := (mem_primeSet hPm).1.ne_zero
    have hPw : P < 2 ^ E.w := by have := (mem_primeSet hPm).2.2; omega
    have hV' : τ.reg aqV = P := hpV P rfl
    have e5 : den E (.asg tpP (.r aqV)) τ = (.ok (τ.set tpP P), 2) := by
      rw [tp_asg_r τ _ _ (by rw [hV']; exact hPw), hV']
    obtain ⟨τ1, c1, hs1, hc1, hp1, hpre⟩ := hSu P (τ.set tpP P) hPm (by simp)
      (fun y hy => by
        have : y ≠ tpP := fun h => hy (by simp [tpW, h])
        simp only [St.set_reg, if_neg this]; exact hfr4 y hy)
      (by simp [harr])
    have hN1 : τ1.reg tpN = n * Nv + 1 := by
      rw [den_frame su _ τ1 (by rw [hs1]) tpN hsuN]
      simp only [St.set_reg, show tpN ≠ tpP by decide, ite_false]
      rw [hfr4 tpN (by simp [tpW, wr, primeC, pqTry, pqAcc, ptC, ptBody]), hN]
    obtain ⟨τ2, c2, hd2, hc2, hp2, hv2, -, -⟩ := allC_den ρw qJ qV Ct tg u P Pre trun (hT P hPm) (hPs P)
      hJ hNn hV hjJ hjN hjV τ1 hw hNw hN1 hpre
    have hlt : ∀ b : Bool, (if b then 1 else 0 : ℕ) < 2 ^ E.w := fun b => by
      have : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
      cases b <;> simp <;> omega
    have hfin : ∃ c6, den E (.ite (.r tpV) (.k 1) (.halt false) (.halt true)) τ2 =
        (.halt (runP (allRun Nv n (trun u P)) ρw τ1.pos).1, c6) ∧ c6 ≤ 7 := by
      cases hb : (runP (allRun Nv n (trun u P)) ρw τ1.pos).1
      · rw [hb] at hv2
        rw [al_ite_t rfl rfl (by simp only [ev, hv2]; simp only [Bool.false_eq_true, ite_false, Nat.zero_mod, Nat.mod_eq_of_lt h1w]; omega)]; exact ⟨6, by simp [den], by omega⟩
      · rw [hb] at hv2
        rw [al_ite_f rfl rfl (by simp only [ev, hv2]; simp only [ite_true, Nat.mod_eq_of_lt h1w]; omega)]; exact ⟨7, by simp [den], by omega⟩
    obtain ⟨c6, hfin, hc6⟩ := hfin
    have hit : den E (.ite (.r aqF) (.k 1) (.halt false)
        (.seq (.asg tpP (.r aqV)) (.seq su (.seq (allC qJ qV tg) (.ite (.r tpV) (.k 1) (.halt false) (.halt true))))))
        τ = (.halt (runP (allRun Nv n (trun u P)) ρw τ1.pos).1, 6 + (2 + (c1 + (c2 + c6)))) := by
      rw [al_ite_f rfl rfl (by simp [ev, hpF])]
      simp only [ecost_r, ecost_k, cc_one]
      rw [den_seq_ok e5, den_seq_ok hs1, den_seq_ok hd2, hfin]
    refine ⟨8 + (cp + (6 + (2 + (c1 + (c2 + c6))))), ?_, by nlinarith⟩
    rw [blkC, den_seq_ok eP, den_seq_ok hpd, hit]
    simp only [Option.elim, hbody P hP0, hp1, St.set_pos]

end

end SS.Fast.Impl.HL
