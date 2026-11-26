import Submission.Fast.HL.AlFastOut

/-!
# Fast alias output: `OSpec` and the whole stage

`outFA_spec`: the fast output routine `outFA` meets `OSpec` for `outBal`, with cost
`2 Z (700 n + 800) + cap (600 n + 1000) + 200 n + 3000`, where `Z` bounds `2^(m + ⌈b/2⌉)` and `2^(m + ⌈(n-b)/2⌉)`
for every balance point `b = bal n m h k`. `stage_outFA`: the alias stage with `outFA`.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast.Impl.HL

open SS.Fast

section
variable {E : Env}

/-- The fast output routine meets `OSpec` for `outBal`. -/
theorem outFA_spec {n : ℕ} (m h cap W L' k' Z Fmax : ℕ) (c : Fin n → ℤ) (P t T : ℤ)
    (hA1 : 1 ≤ E.A) (hw : 3 ≤ E.w) (hnw : n < E.w) (h2n : 2 ^ n + 1 < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hhw : h < 2 ^ E.w) (hAh : E.A * (h + 1) ≤ 2 ^ (E.w - 1)) (hPw : 2 ^ (L' + k') < 2 ^ E.w)
    (hWT : |T| + ∑ i, |bred c P i| + 2 ^ (L' + k') ≤ W) (hWw : (2 ^ (L' + k') + 1) * W < 2 ^ E.w)
    (hW3 : W ≤ 2 ^ (E.w - 3)) (hcW : ∑ i, |c i| ≤ W)
    (hTw : |T| + W < 2 ^ (E.w - 1)) (htw : |t| + ∑ i, |c i| < 2 ^ (E.w - 1))
    (hAc : E.A * (4 * cap + 4) ≤ 2 ^ (E.w - 1))
    (hKw : ((2 * W + 1) * (2 * W + 1) + 1) * (cap + 1) < 2 ^ E.w)
    (hFm : Fmax + 1 < 2 ^ E.w) (hAF : E.A * (Fmax + 1) ≤ 2 ^ (E.w - 1))
    (hZ : ∀ k ≤ h, 2 ^ (m + (bal n m h k - bal n m h k / 2)) ≤ Z ∧
      2 ^ (m + (n - bal n m h k - (n - bal n m h k) / 2)) ≤ Z)
    (hAZ : E.A * (4 * Z + 4) ≤ 2 ^ (E.w - 1)) (hPZ : (2 ^ (L' + k') + 1) * (Z + 1) < 2 ^ E.w)
    (hcZ : cap + 1 + Z < 2 ^ E.w) :
    OSpec E n m h L' k' outFA zaFnd (outBal m h cap c P t T)
      (2 * (Z * (700 * n + 800)) + cap * (600 * n + 1000) + 200 * n + 3000) cap Fmax
      (oKeep E m h cap W c P t T) := by
  rintro ⟨M, F, k, p', j'⟩ σ hd hK hT hFx
  simp only [DOk] at hd
  obtain ⟨hMc, hkh, hp1, hp2, hjp⟩ := hd
  simp only [TrOut] at hT
  obtain ⟨-, tM, tF, tk, tp, tj⟩ := hT
  obtain ⟨kW, kCap, kH, kT, kt, kN, qkB, qkC, kBal⟩ := hK
  have hp : 0 < p' := by omega
  have hBs : ∑ i, |bred c P i| ≤ W := by have := abs_nonneg T; linarith
  have hWw' : (p' + 1) * W < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hWw
  have hpZ : (p' + 1) * (Z + 1) < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hPZ
  have eB : wR (extF (bred c P)) (finsetToMask F) (finsetToMask F) n = -∑ i ∈ F, bred c P i := by
    rw [← wM_eq_wR, wM_self]
  have eC : wR (extF c) (finsetToMask F) (finsetToMask F) n = -∑ i ∈ F, c i := by rw [← wM_eq_wR, wM_self]
  have sB := abs_sumF_le F (bred c P)
  have sC := abs_sumF_le F c
  have hTB : |T + wR (extF (bred c P)) (finsetToMask F) (finsetToMask F) n| < 2 ^ (E.w - 1) := by
    rw [eB]; calc _ ≤ |T| + |-∑ i ∈ F, bred c P i| := abs_add_le _ _
      _ < _ := by rw [abs_neg]; linarith
  have hTC : |t + wR (extF c) (finsetToMask F) (finsetToMask F) n| < 2 ^ (E.w - 1) := by
    rw [eC]; calc _ ≤ |t| + |-∑ i ∈ F, c i| := abs_add_le _ _
      _ < _ := by rw [abs_neg]; linarith
  have hfw : σ.reg asF + cap + 1 < 2 ^ E.w := by omega
  have hAf : E.A * (σ.reg asF + cap + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAF
  obtain ⟨τ, cc, LL, RL, hden, hcost, hLnd, hRnd, hLs, hRs0, hgood, hbad, hpre⟩ := outFA_den (E := E) c P F M m h k
    p' j' W cap (σ.reg asF) Z T t σ hA1 hw hnw h2n tF tM hMc kN hA tk hkh hhw hAh kH tp hp tj hjp qkB qkC (kBal k hkh)
    kT kt kW hBs hcW hW3 hWw' hTB hTC kCap rfl hfw hAf (hZ k hkh).1 (hZ k hkh).2 hAZ hpZ hcZ hAc hKw
  set Fm := finsetToMask F with hFm'
  set ρR := zenc E.w (T + wR (extF (bred c P)) Fm Fm n - j' + (p' * W : ℕ)) % p' with hρR
  -- the math side
  have hρ : ((ρR : ℕ) : ℤ) = (T - ∑ i ∈ F, bred c P i - j') % (p' : ℤ) := by
    have hab : |T + wR (extF (bred c P)) Fm Fm n - j'| ≤ (W : ℤ) := by
      rw [eB]
      have hj' : ((j' : ℕ) : ℤ) ≤ 2 ^ (L' + k') := by exact_mod_cast (by omega : j' ≤ 2 ^ (L' + k'))
      have hj0 : (0 : ℤ) ≤ j' := by positivity
      calc |T + -∑ i ∈ F, bred c P i - j'| ≤ |T + -∑ i ∈ F, bred c P i| + |(j' : ℤ)| := abs_sub _ _
        _ ≤ |T| + |-∑ i ∈ F, bred c P i| + |(j' : ℤ)| := by linarith [abs_add_le T (-∑ i ∈ F, bred c P i)]
        _ ≤ W := by rw [abs_neg, abs_of_nonneg hj0]; push_cast at hWT; linarith
    have rv := (res_val E.w _ W p' hp hab hWw').1
    rw [hρR, Int.natCast_mod, rv, Int.add_mul_emod_self_left, eB, sub_eq_add_neg T]
  have hRs : ∀ y, y ∈ RL ↔ y ∈ maskL c P F (Rset (balSel n m h) M k) M (h - k) p'
      ((T - ∑ i ∈ F, bred c P i - j') % (p' : ℤ)) := by
    intro y; rw [← hρ]; exact hRs0 y
  have hcL := card_eq_len hLnd hLs
  have hcR := card_eq_len hRnd hRs
  have hcP : (pairsM c P t T F (balSel n m h M k) (Rset (balSel n m h) M k) M k (h - k) p' j').card =
      pcntL (fun x => wR (extF (bred c P)) Fm x n) (fun x => wR (extF c) Fm x n) (T + wR (extF (bred c P)) Fm Fm n)
        (t + wR (extF c) Fm Fm n) LL RL := by
    rw [pcnt_eq, pairCnt_eq c P t T F _ _ M k (h - k) p' j' LL RL hLnd hRnd hLs hRs]
  have hcF : foundM c P t T F (balSel n m h M k) (Rset (balSel n m h) M k) M k (h - k) p' j' =
      ((pfndL (fun x => wR (extF (bred c P)) Fm x n) (fun x => wR (extF c) Fm x n) (T + wR (extF (bred c P)) Fm Fm n)
        (t + wR (extF c) Fm Fm n) Fm LL RL).map (maskToFinset n)).toFinset := by
    rw [pfnd_eq, foundL_eq c P t T F _ _ M k (h - k) p' j' LL RL hLs hRs]
  have ho : outBal m h cap c P t T (M, F, k, p', j') = if (cap < LL.length ∨ cap < RL.length ∨
      cap < pcntL (fun x => wR (extF (bred c P)) Fm x n) (fun x => wR (extF c) Fm x n)
        (T + wR (extF (bred c P)) Fm Fm n) (t + wR (extF c) Fm Fm n) LL RL) then .fail else
      .found ((pfndL (fun x => wR (extF (bred c P)) Fm x n) (fun x => wR (extF c) Fm x n)
        (T + wR (extF (bred c P)) Fm Fm n) (t + wR (extF c) Fm Fm n) Fm LL RL).map (maskToFinset n)).toFinset := by
    rw [outBal, outG_eq_outM c P t T (balSel n m h) h cap (fun M k => balSel_sub n m h M k)]
    unfold outM; simp only; rw [hcL, hcR, hcP, hcF]
  have pl := pfndL_le_pcntL (fun x => wR (extF (bred c P)) Fm x n) (fun x => wR (extF c) Fm x n)
    (T + wR (extF (bred c P)) Fm Fm n) (t + wR (extF c) Fm Fm n) Fm RL LL
  have fr : ∀ y, y ∉ wr outFA → τ.reg y = σ.reg y := den_frame _ _ _ (by rw [hden])
  have fa : ∀ a, a ∉ sa outFA → τ.arr a = σ.arr a := den_arrF E _ _ _ (by rw [hden])
  have hpos : τ.pos = σ.pos := den_pos (E := E) outFA σ τ outFA_noRnd (by rw [hden])
  refine ⟨τ, cc, hden, hcost, hpos, ?_, outG_ne_yes c P t T (balSel n m h) h cap _, ?_, ?_, hpre, ?_, ?_, ?_⟩
  · refine ⟨by rw [fr _ (by decide), kW], by rw [fr _ (by decide), kCap], by rw [fr _ (by decide), kH],
      by rw [fr _ (by decide), kT], by rw [fr _ (by decide), kt], by rw [fr _ (by decide), kN],
      fun i hi => by rw [fa _ (by decide), qkB i hi], fun i hi => by rw [fa _ (by decide), qkC i hi],
      fun k' hk' => by rw [fa _ (by decide), kBal k' hk']⟩
  · by_cases hg : LL.length ≤ cap ∧ RL.length ≤ cap ∧ pcntL (fun x => wR (extF (bred c P)) Fm x n)
        (fun x => wR (extF c) Fm x n) (T + wR (extF (bred c P)) Fm Fm n) (t + wR (extF c) Fm Fm n) LL RL ≤ cap
    · obtain ⟨L', -, g1, -⟩ := hgood hg.1 hg.2.1 hg.2.2; rw [g1]; omega
    · rw [hbad hg]
  · by_cases hg : LL.length ≤ cap ∧ RL.length ≤ cap ∧ pcntL (fun x => wR (extF (bred c P)) Fm x n)
        (fun x => wR (extF c) Fm x n) (T + wR (extF (bred c P)) Fm Fm n) (t + wR (extF c) Fm Fm n) LL RL ≤ cap
    · obtain ⟨L', hpm, g1, -⟩ := hgood hg.1 hg.2.1 hg.2.2; rw [g1, hpm.length_eq]; omega
    · rw [hbad hg]; omega
  · intro S hS
    rw [ho] at hS
    split_ifs at hS with hc
    simp only [TOut.found.injEq] at hS
    have hg : LL.length ≤ cap ∧ RL.length ≤ cap ∧ pcntL (fun x => wR (extF (bred c P)) Fm x n)
        (fun x => wR (extF c) Fm x n) (T + wR (extF (bred c P)) Fm Fm n) (t + wR (extF c) Fm Fm n) LL RL ≤ cap := by
      omega
    obtain ⟨L', hpm, g1, g2⟩ := hgood hg.1 hg.2.1 hg.2.2
    rw [← hS, g1, fset_list n (τ.arr zaFnd) (σ.reg asF) _ g2]
    exact List.toFinset_eq_of_perm _ _ (hpm.symm.map _)
  · intro hf
    rw [ho] at hf
    split_ifs at hf with hc
    · exact hbad (by omega)
  · intro y hy
    simp only [trIn, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact fr _ (by decide)

end

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
/-- The whole alias stage with the fast output routine `outFA`: `N` trials, each followed by `outFA`; the tape
position and the stage's result are those of `stage … (outBal …)`, the found sets being the masks
`aFnd[0 … asF)`. -/
theorem stage_outFA {n : ℕ} (aE : ℕ) (haE : aE < 1450) (m h cap W L' k' Z Fmax : ℕ) (c : Fin n → ℤ) (P t T : ℤ)
    (K Lc R N : ℕ) (σ : St)
    (hA1 : 1 ≤ E.A) (hw : 3 ≤ E.w) (hnw : n < E.w) (hmn : m ≤ n) (h2n : 2 ^ n + 1 < 2 ^ E.w)
    (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hAh : E.A * (h + 1) ≤ 2 ^ (E.w - 1)) (hPw : 2 ^ (L' + k') < 2 ^ E.w)
    (hWT : |T| + ∑ i, |bred c P i| + 2 ^ (L' + k') ≤ W) (hWw : (2 ^ (L' + k') + 1) * W < 2 ^ E.w)
    (hW3 : W ≤ 2 ^ (E.w - 3)) (hcW : ∑ i, |c i| ≤ W)
    (hTw : |T| + W < 2 ^ (E.w - 1)) (htw : |t| + ∑ i, |c i| < 2 ^ (E.w - 1))
    (hAc : E.A * (4 * cap + 4) ≤ 2 ^ (E.w - 1))
    (hKW : ((2 * W + 1) * (2 * W + 1) + 1) * (cap + 1) < 2 ^ E.w)
    (hFm : Fmax + 1 < 2 ^ E.w) (hAF : E.A * (Fmax + 1) ≤ 2 ^ (E.w - 1))
    (hZ : ∀ k ≤ h, 2 ^ (m + (bal n m h k - bal n m h k / 2)) ≤ Z ∧
      2 ^ (m + (n - bal n m h k - (n - bal n m h k) / 2)) ≤ Z)
    (hAZ : E.A * (4 * Z + 4) ≤ 2 ^ (E.w - 1)) (hPZ : (2 ^ (L' + k') + 1) * (Z + 1) < 2 ^ E.w)
    (hcZ : cap + 1 + Z < 2 ^ E.w)
    (hKw : K < 2 ^ E.w) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (hN : σ.reg apN = n) (hK : σ.reg apK = K) (hm : σ.reg apm = m) (hH : σ.reg atH1 = h + 1)
    (hLc : σ.reg atLc = Lc) (hqA : σ.reg aqA = 2 ^ L') (hqB : σ.reg aqB = 2 ^ (L' + k')) (hqR : σ.reg aqR = R)
    (hhw : h + 1 < 2 ^ E.w) (hLcw : Lc < 2 ^ E.w) (hbh : bitsFor (h + 1) ≤ Lc + 1) (hbhw : bitsFor (h + 1) < E.w)
    (hL1 : 1 ≤ L') (hLk : L' + k' ≤ Lc + 1) (hLkw : L' + k' < E.w) (hBw : 2 ^ (L' + k') + 2 < 2 ^ E.w)
    (hRw : (R + 2) * (R + 2) < 2 ^ E.w) (hRB : 2 ^ (L' + k') < (R + 2) * (R + 2))
    (hNr : σ.reg asN = N) (hNw : N < 2 ^ E.w) (hcapF : N * cap ≤ Fmax) (hK0 : oKeep E m h cap W c P t T σ) :
    ∃ τ c', den E (stageC aE outFA) σ = (.ok τ, c') ∧
      c' ≤ N * ((m * (50 * n + 23 * K + 203) + 40 * n + 2 * (15 * Lc + 23 * K + 40) + K * (40 * R + 63) + 200) +
        (2 * (Z * (700 * n + 800)) + cap * (600 * n + 1000) + 200 * n + 3000) + 7) + 10 ∧
      τ.pos = (runP (stage (w := E.w) n m h L' k' K N (outBal m h cap c P t T)) ρw σ.pos).2 ∧
      (runP (stage (w := E.w) n m h L' k' K N (outBal m h cap c P t T)) ρw σ.pos).1 =
        .found (fset n (τ.arr zaFnd) 0 (τ.reg asF)) ∧
      τ.reg asT = 2 ∧ oKeep E m h cap W c P t T τ ∧ (∀ y ∈ trIn, τ.reg y = σ.reg y) := by
  have hO := outFA_spec (E := E) m h cap W L' k' Z Fmax c P t T hA1 hw hnw h2n hA (by omega) hAh hPw hWT hWw hW3
    hcW hTw htw hAc hKW hFm hAF hZ hAZ hPZ hcZ
  refine stageC_den ρw hρ aE zaFnd outFA (outBal m h cap c P t T) _ cap Fmax (oKeep E m h cap W c P t T) m h L' k'
    hO (by omega) ?_ ?_ K Lc R N σ (by omega) hnw hmn hKw hA hρw hN hK hm hK0.2.2.2.2.2.1 hH hLc hqA hqB hqR hhw hLcw
    hbh hbhw hL1 hLk hLkw hBw hRw hRB hNr hNw hcapF hK0
  · intro σ' τ' hK' hr ha
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hK'
    refine ⟨by rw [hr _ (zq_nwr aE _ (by omega) (by omega)), k1], by rw [hr _ (zq_nwr aE _ (by omega) (by omega)), k2],
      by rw [hr _ (zq_nwr aE _ (by omega) (by omega)), k3], by rw [hr _ (zq_nwr aE _ (by omega) (by omega)), k4],
      by rw [hr _ (zq_nwr aE _ (by omega) (by omega)), k5],
      by rw [hr _ (trIn_nwr aE _ (by simp [trIn])), k6],
      fun i hi => by rw [ha _ (by omega), k7 i hi], fun i hi => by rw [ha _ (by omega), k8 i hi],
      fun k hk => by rw [ha _ (by omega), k9 k hk]⟩
  · intro σ' v hK'
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hK'
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [St.set_reg, St.set_arr] <;> first | (rwa [if_neg (by decide)]) | assumption

end

end SS.Fast.Impl.HL
