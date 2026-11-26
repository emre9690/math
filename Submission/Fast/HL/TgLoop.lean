import Submission.Fast.HL.TgLt

/-!
# The carry-stage loop of the per-target routine

`tgLp oc aFnd = rep tgR tgNn (tgSt oc aFnd)`: the `n` carry stages `r = 0 … n − 1`, each run with the carry
target `t % P + r P`. `tg_loop_den`: the loop reads the words of `seqL (range n) st`, every result is a found set,
and the accumulated masks in array `1701` are exactly the union of the found sets.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-- The carry-stage loop. -/
def tgLp (oc : Cm) (aFnd : ℕ) : Cm := .rep tgR tgNn (tgSt oc aFnd)

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
theorem tg_loop_den {n : ℕ} (oc : Cm) (aFnd : ℕ) (outA : ℕ → Draw n → TOut n) (Cout cap Fmax : ℕ)
    (m h W L' k' Ka Lc2 R Ntr : ℕ) (c : Fin n → ℤ) (P : ℕ) (t : ℤ) (σ : St)
    (hO : ∀ r < n, OSpec E n m h L' k' oc aFnd (outA r) Cout cap Fmax (oKeep E m h cap W c P t (t % P + r * P)))
    (hwO : ∀ y ∈ wr oc, tgOR y) (hsO : ∀ a ∈ sa oc, tgOR a) (hFE : aFnd ≠ 1440) (hF1 : aFnd ≠ 1701)
    (hK : ∃ t0 T0, oKeep E m h cap W c P t0 T0 σ)
    (hN : σ.reg apN = n) (hKr : σ.reg apK = Ka) (hm : σ.reg apm = m) (hH : σ.reg atH1 = h + 1)
    (hLc : σ.reg atLc = Lc2) (hqA : σ.reg aqA = 2 ^ L') (hqB : σ.reg aqB = 2 ^ (L' + k')) (hqR : σ.reg aqR = R)
    (h_N : σ.reg svN = Ntr) (h_P : σ.reg svP = P) (h_Mk : σ.reg svMk = 2 ^ n - 1) (h_n : σ.reg tgNn = n)
    (h_Tm : σ.reg tgTm = (t % P).toNat) (h_t : σ.reg tgt = zenc E.w t) (h_L : σ.reg tgL = 0)
    (hw : 3 ≤ E.w) (hnw : n < E.w) (hmn : m ≤ n) (hKw : Ka < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hρw : ∀ p, E.ρ p < 2 ^ E.w) (hhw : h + 1 < 2 ^ E.w) (hLcw : Lc2 < 2 ^ E.w)
    (hbh : bitsFor (h + 1) ≤ Lc2 + 1) (hbhw : bitsFor (h + 1) < E.w) (hL1 : 1 ≤ L') (hLk : L' + k' ≤ Lc2 + 1)
    (hLkw : L' + k' < E.w) (hBw : 2 ^ (L' + k') + 2 < 2 ^ E.w) (hRw : (R + 2) * (R + 2) < 2 ^ E.w)
    (hRB : 2 ^ (L' + k') < (R + 2) * (R + 2)) (hNw : Ntr < 2 ^ E.w) (hcapF : Ntr * cap ≤ Fmax) (hP0 : 0 < P)
    (hnP : n * P < 2 ^ E.w) (hnF : n * Fmax < 2 ^ E.w) (hAM : E.A * (n * Fmax + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ cst Lacc, den E (tgLp oc aFnd) σ = (.ok τ, cst) ∧
      cst ≤ n * (tgSB n m h Ka Lc2 R Ntr Cout + Fmax * 15 + 33) + 3 ∧
      τ.pos = (runP (seqL (List.range n) fun r => stage (w := E.w) n m h L' k' Ka Ntr (outA r)) ρw σ.pos).2 ∧
      foundU (runP (seqL (List.range n) fun r => stage (w := E.w) n m h L' k' Ka Ntr (outA r)) ρw σ.pos).1 =
        mset n Lacc ∧
      (runP (seqL (List.range n) fun r => stage (w := E.w) n m h L' k' Ka Ntr (outA r)) ρw σ.pos).1.any
        (fun r => r.2.isYes) = false ∧
      ArrL 1701 Lacc τ ∧ τ.reg tgL = Lacc.length ∧ Lacc.length ≤ n * Fmax ∧ (∀ x ∈ Lacc, x < 2 ^ n) ∧
      (∃ t0 T0, oKeep E m h cap W c P t0 T0 τ) ∧ (∀ y ∈ trIn, τ.reg y = σ.reg y) ∧
      (∀ y, tgFr y → y ≠ tgR → τ.reg y = σ.reg y) ∧ (∀ a, ¬ tgOR a → a ≠ 1701 → τ.arr a = σ.arr a) := by
  set st : ℕ → Prog (BitVec E.w) (TOut n) := fun r => stage (w := E.w) n m h L' k' Ka Ntr (outA r) with hst
  have hn2 : n < 2 ^ E.w := lt_trans hnw Nat.lt_two_pow_self
  let I : ℕ → St → Prop := fun k τ => ∃ Lacc, ArrL 1701 Lacc τ ∧ τ.reg tgL = Lacc.length ∧
    Lacc.length ≤ k * Fmax ∧ (∀ x ∈ Lacc, x < 2 ^ n) ∧
    τ.pos = (runP (seqL (List.range k) st) ρw σ.pos).2 ∧
    foundU (runP (seqL (List.range k) st) ρw σ.pos).1 = mset n Lacc ∧
    (runP (seqL (List.range k) st) ρw σ.pos).1.any (fun r => r.2.isYes) = false ∧
    (∃ t0 T0, oKeep E m h cap W c P t0 T0 τ) ∧ (∀ y ∈ trIn, τ.reg y = σ.reg y) ∧
    (∀ y, tgFr y → y ≠ tgR → τ.reg y = σ.reg y) ∧ (∀ a, ¬ tgOR a → a ≠ 1701 → τ.arr a = σ.arr a)
  have h0 : I 0 σ := ⟨[], fun i hi => by simp at hi, by rw [h_L]; rfl, by simp, by simp,
    by simp [seqL], by simp [seqL, foundU, mset], by simp [seqL], hK, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩
  have hNr : σ.reg tgNn < 2 ^ E.w := by rw [h_n]; exact hn2
  obtain ⟨τ, cst, hd, hc, hI⟩ := rep_inv (E := E) (s := tgSt oc aFnd) (c := tgR) (n := tgNn) (σ := σ) hNr
    (tgSB n m h Ka Lc2 R Ntr Cout + Fmax * 15 + 30) I h0 (by
      intro k hk τ ⟨Lacc, hL, hLl, hLk', hLb, hp, hfd, hy, hK', hin, hfr, har⟩
      rw [h_n] at hk
      have r1 : ∀ y, tgFr y → y ≠ tgR → (τ.set tgR k).reg y = σ.reg y := fun y a b => by
        simp only [St.set_reg]; rw [if_neg b, hfr y a b]
      have r2 : ∀ y ∈ trIn, (τ.set tgR k).reg y = σ.reg y := fun y hy => by
        have : y ≠ tgR := by simp only [trIn, List.mem_cons, List.not_mem_nil, or_false] at hy; omega
        simp only [St.set_reg]; rw [if_neg this, hin y hy]
      obtain ⟨t0, T0, hK0⟩ := hK'
      obtain ⟨τ', c1, l, hd1, hc1, hp1, hr1, hL1, hLl1, hl1, hlb1, hK1, hin1, hfr1, har1⟩ :=
        tg_st_den ρw hρ oc aFnd (outA k) Cout cap Fmax m h W L' k' Ka Lc2 R Ntr c P t k (τ.set tgR k) Lacc
          (hO k hk) hwO hsO hFE hF1 ⟨t0, T0, hK0.tg t0 T0 (fun y hy => by simp only [St.set_reg]; rw [if_neg (by omega)])
            (fun a _ => rfl) (by simp only [St.set_reg]; exact hK0.2.2.2.1) (by simp only [St.set_reg]; exact hK0.2.2.2.2.1)⟩
          (by rw [r2 _ (by simp [trIn]), hN]) (by rw [r2 _ (by simp [trIn]), hKr]) (by rw [r2 _ (by simp [trIn]), hm])
          (by rw [r2 _ (by simp [trIn]), hH]) (by rw [r2 _ (by simp [trIn]), hLc]) (by rw [r2 _ (by simp [trIn]), hqA])
          (by rw [r2 _ (by simp [trIn]), hqB]) (by rw [r2 _ (by simp [trIn]), hqR])
          (by rw [r1 _ (by simp [tgFr]) (by decide), h_N]) (by rw [r1 _ (by simp [tgFr]) (by decide), h_P])
          (by rw [r1 _ (by simp [tgFr]) (by decide), h_Mk]) (by simp)
          (by rw [r1 _ (by simp [tgFr]) (by decide), h_Tm]) (by rw [r1 _ (by simp [tgFr]) (by decide), h_t])
          hL (by simp only [St.set_reg]; rw [if_neg (by decide), hLl]) hLk' hk
          hw hnw hmn hKw hA hρw hhw hLcw hbh hbhw hL1 hLk hLkw hBw hRw hRB hNw hcapF hP0 hnP hnF hAM
      refine ⟨τ', c1, hd1, hc1, Lacc ++ l, hL1, hLl1, ?_, ?_, ?_, ?_, ?_, ⟨_, _, hK1⟩, ?_, ?_, ?_⟩
      · simp only [List.length_append]; rw [Nat.succ_mul]; omega
      · intro x hx; rcases List.mem_append.mp hx with hx | hx
        · exact hLb x hx
        · exact hlb1 x hx
      · rw [List.range_succ, tg_runP_seqL_snoc, hp1]; simp only [St.set_pos, hp, hst]
      · rw [List.range_succ, tg_runP_seqL_snoc]
        simp only [St.set_pos] at hr1
        rw [← hp, hr1, tg_foundU_snoc, hfd, tg_mset_append]; rfl
      · rw [List.range_succ, tg_runP_seqL_snoc]
        simp only [St.set_pos] at hr1
        rw [← hp, hr1, tg_any_snoc, hy]
      · intro y hy; rw [hin1 y hy, r2 y hy]
      · intro y hy hyR; rw [hfr1 y hy, r1 y hy hyR]
      · intro a ha1 ha2; rw [har1 a ha1 ha2]; exact har a ha1 ha2)
  obtain ⟨Lacc, hL, hLl, hLk', hLb, hp, hfd, hy, hK', hin, hfr, har⟩ := hI
  rw [h_n] at hLk' hp hfd hy hc
  refine ⟨τ.set tgR (σ.reg tgNn), cst, Lacc, hd, ?_, by simpa [h_n] using hp, hfd, hy, hL, ?_, hLk', hLb, ?_,
    ?_, ?_, ?_⟩
  · calc cst ≤ n * (tgSB n m h Ka Lc2 R Ntr Cout + Fmax * 15 + 30 + 3) + 3 := hc
      _ = n * (tgSB n m h Ka Lc2 R Ntr Cout + Fmax * 15 + 33) + 3 := by ring
  · simp only [St.set_reg]; rw [if_neg (by decide), hLl]
  · obtain ⟨t0, T0, hK0⟩ := hK'
    exact ⟨t0, T0, hK0.tg t0 T0 (fun y hy => by simp only [St.set_reg]; rw [if_neg (by omega)]) (fun a _ => rfl)
      (by simp only [St.set_reg]; exact hK0.2.2.2.1) (by simp only [St.set_reg]; exact hK0.2.2.2.2.1)⟩
  · intro y hy
    have : y ≠ tgR := by simp only [trIn, List.mem_cons, List.not_mem_nil, or_false] at hy; omega
    simp only [St.set_reg]; rw [if_neg this, hin y hy]
  · intro y hy hyR; simp only [St.set_reg]; rw [if_neg hyR, hfr y hy hyR]
  · intro a ha1 ha2; exact har a ha1 ha2

end

end SS.Fast.Impl.HL
