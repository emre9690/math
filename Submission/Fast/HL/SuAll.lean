import Submission.Fast.HL.SuMain
import Submission.Fast.Assembly.Full

/-!
# The algorithm `fullRun` is what the machine runs

`spK p …`: the counts `SuK` taken from the parameters `p`.  `spOutC`: the checksum output routine of the Chk files as
the `outC` argument of `fullRun`.  `sp_fullRun`: `fullRun` with these is `mainRun` whose body is, for `P ≠ 0`, the
loop over the target programs `suTrun` that `suTg` runs.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-- The counts of the setup, from the parameters. -/
def spK (p : Par) (F L Kb Lc HB W1 W2 Lc2 R Fmax : ℕ) : SuK where
  F := F
  L := L
  N := p.Nc
  MM := p.MM
  K := p.Kc
  Kb := Kb
  Lc := Lc
  CL := p.capL
  CD := p.capD
  HB := HB
  m := p.m
  h := p.h
  cap := p.cap
  W1 := W1
  W2 := W2
  L' := p.L'
  k' := p.k'
  Ka := p.Ka
  Lc2 := Lc2
  R := R
  Ntr := p.Ntr
  Fmax := Fmax

/-- The checksum output of the machine, as the `outC` of `fullRun`. -/
noncomputable def spOutC {n : ℕ} (p : Par) (e : Fin n ≃ Co p.q p.d p.s) (F L : ℕ) (a : Fin n → ℤ) (tS : ℤ)
    (u : Fin n → Fin (p.Nv + 1)) (P j : ℕ) :
    (Co p.q p.d p.s → ZMod P) → (LI p.q p.d → Option (ZMod P)) → (Pat p.q p.d × Fin p.Nc → Fin p.MM) → Option ℂ :=
  if hP : P = 0 then fun _ _ _ => none else
    haveI : NeZero P := ⟨hP⟩
    outF e F L p.Nc p.MM ((tOf n p.Nv tS j : ℤ) : ZMod P) (cOf p.Nv a u)

/-- The body that the machine's block runs for the tie vector `u` and the prime `P`. -/
noncomputable def spBody (w : ℕ) {n : ℕ} (p : Par) (e : Fin n ≃ Co p.q p.d p.s) (k : SuK) (a : Fin n → ℤ) (tS : ℤ)
    (outA : (Fin n → Fin (p.Nv + 1)) → ℕ → ℕ → ℕ → Draw n → TOut n) (u : Fin n → Fin (p.Nv + 1)) (P : ℕ) :
    Prog (BitVec w) Bool :=
  if P = 0 then ret false else allRun p.Nv n (suTrun w e k p.Nv a tS outA u P)

theorem spBody_ne {w n : ℕ} (p : Par) (e : Fin n ≃ Co p.q p.d p.s) (k : SuK) (a : Fin n → ℤ) (tS : ℤ)
    (outA : (Fin n → Fin (p.Nv + 1)) → ℕ → ℕ → ℕ → Draw n → TOut n) (u : Fin n → Fin (p.Nv + 1)) (P : ℕ)
    (hP : P ≠ 0) : spBody w p e k a tS outA u P = allRun p.Nv n (suTrun w e k p.Nv a tS outA u P) := by
  simp [spBody, hP]

/-- **`fullRun` is the machine's program**: with the machine's checksum output and the decision rule `decR`. -/
theorem sp_fullRun {w n : ℕ} (p : Par) (e : Fin n ≃ Co p.q p.d p.s) (F L Kb Lc HB W1 W2 Lc2 R Fmax : ℕ)
    (a : Fin n → ℤ) (tS : ℤ) (pOut : Finset (Fin n) → Option Bool)
    (outA : (Fin n → Fin (p.Nv + 1)) → ℕ → ℕ → ℕ → Draw n → TOut n) :
    fullRun (w := w) p e a pOut (spOutC p e F L a tS) outA (fun P => decR P) =
      mainRun n p.Kp p.Nv p.Lv p.Kv p.L0 p.k0 p.K0 pOut
        (spBody w p e (spK p F L Kb Lc HB W1 W2 Lc2 R Fmax) a tS outA) := by
  unfold fullRun
  congr 1
  funext u P
  by_cases hP : P = 0
  · simp [bodyRun, spBody, hP]
  · rw [spBody_ne _ _ _ _ _ _ _ _ hP]
    simp only [bodyRun, dif_neg hP]
    congr 1
    funext j
    simp only [suTrun, dif_neg hP, chkU, spOutC, spK]

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
/-- **The whole algorithm on the machine, with the setup and the per-target step plugged in.** -/
theorem sp_main {n q d s : ℕ} (hT0 : TLay E) (e : Fin n ≃ Co q d s) (k : SuK) (Nv : ℕ) (a : Fin n → ℤ) (aN : ℕ → ℕ)
    (tS : ℤ) (cs : ℕ) (hcs : (cs : ℤ) = Cw n Nv * tS) (hcw : cs + n * Nv < 2 ^ E.w)
    (aIn ag a0S a0T a1S a1T au : ℕ) (cap M t Kp Lv Kv : ℕ)
    (oc : Cm) (outA : (Fin n → Fin (Nv + 1)) → ℕ → ℕ → ℕ → Draw n → TOut n) (Cout : ℕ)
    (body : (Fin n → Fin (Nv + 1)) → ℕ → Prog (BitVec E.w) Bool)
    (hbody : ∀ u P, P ≠ 0 → body u P = allRun Nv n (suTrun E.w e k Nv a tS outA u P))
    (L0 k0 R K0 : ℕ) (σ : St)
    (hWF : WFc E (blkC (suCode aIn au) suJ tgO (suTg oc)))
    -- the output routine of the carry stages
    (hO : ∀ u P (_ : NeZero P), P ∈ primeSet L0 k0 → ∀ j ≤ n * Nv, ∀ r < n,
      OSpec E n k.m k.h k.L' k.k' oc zaFnd (outA u P j r) Cout k.cap k.Fmax
        (oKeep E k.m k.h k.cap (P * k.W1 + k.W2) (cOf Nv a u) P (tOf n Nv tS j) (tOf n Nv tS j % P + r * P)))
    (hwO : ∀ y ∈ wr oc, tgOR y) (hsO : ∀ a ∈ sa oc, tgOR a)
    -- the setup
    (hIn : SuIn E e k Nv cs σ) (hinN : ∀ i : Fin n, a i = (aN i : ℤ))
    (hNP : ∀ u P (hP : NeZero P), P ∈ primeSet L0 k0 → @SuNP E P hP n q d s e k (cOf Nv a u))
    (hAin : aIn ∉ [ag, a0S, a0T, a1S, a1T, au]) (hdA : ∀ b ∈ [ag, a0S, a0T, a1S, a1T, au], ¬ suPA b)
    (hcv : ∀ i < n, (n * Nv + 1) * aN i + Nv < 2 ^ E.w)
    (hW1 : k.W1 < 2 ^ E.w) (hW2 : k.W2 < 2 ^ E.w)
    -- the preliminary search
    (d01 : a0S ≠ a0T) (d02 : a0S ≠ a1S) (d03 : a0S ≠ a1T) (d12 : a0T ≠ a1S) (d13 : a0T ≠ a1T) (d23 : a1S ≠ a1T)
    (dg0 : ag ≠ a0S) (dg1 : ag ≠ a0T) (dg2 : ag ≠ a1S) (dg3 : ag ≠ a1T)
    (di0 : aIn ≠ a0S) (di1 : aIn ≠ a0T) (di2 : aIn ≠ a1S) (di3 : aIn ≠ a1T) (dig : aIn ≠ ag)
    (hTM : ∑ j ∈ Finset.range n, aN j < M) (hMw : 2 * M < 2 ^ E.w) (hcpw : 2 * cap + 2 < 2 ^ E.w)
    (hcA : E.A * (2 * cap + 2) ≤ 2 ^ (E.w - 1)) (hnA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hKp : Kp < 2 ^ E.w) (hn4 : 4 * n + 4 < 2 ^ E.w)
    (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hN : σ.reg eN = n) (hkN : σ.reg kN = n) (hK' : σ.reg uK = Kp)
    (hCap : σ.reg eCap = cap) (hM : σ.reg eM = M) (hxT : σ.reg xT = t) (hin : ∀ j < n, σ.arr aIn j = aN j)
    -- the tie vector
    (hKv : Kv < 2 ^ E.w) (hNv : Nv + 1 < 2 ^ E.w) (hLv : 2 ^ Lv < 2 ^ E.w)
    (hVM : σ.reg tpVM = Nv + 1) (hVL : σ.reg tpVL = Lv) (hVK : σ.reg tpVK = Kv) (hVn : σ.reg tpn = n)
    -- the prime and the target count
    (hw : 1 ≤ E.w) (hNw : n * Nv + 1 < 2 ^ E.w) (hKw : K0 < 2 ^ E.w) (hBw : 2 ^ (L0 + k0) + 2 < 2 ^ E.w)
    (hRw : (R + 2) * (R + 2) < 2 ^ E.w) (hRB : 2 ^ (L0 + k0) < (R + 2) * (R + 2)) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (hA : σ.reg tpA = 2 ^ L0) (hB : σ.reg tpB = 2 ^ (L0 + k0)) (hR : σ.reg tpR = R) (hK : σ.reg tpK0 = K0)
    (htN : σ.reg tpN = n * Nv + 1) :
    Hl E (mainS aIn ag a0S a0T a1S a1T au (blkC (suCode aIn au) suJ tgO (suTg oc))) σ
      (runP (mainRun n Kp Nv Lv Kv L0 k0 K0 (prelimOut n aN t cap) body) ρw σ.pos).1
      ((17 * n + 10 * Kp + 40) * (n / 2) + 6 * n + 10 + ((58 * cap + 27) * n * 2 + 36 * cap + 42) + 4 +
        ((10 * Kv + 13) * n + 5) + 2 + (K0 * (40 * R + 63) + (38 * n + 21) + (n * Nv + 1) *
          ((8 + tgTB q d n k.L k.N k.K k.Kb k.Lc k.CL k.HB k.m k.h k.Ka k.Lc2 k.R k.Ntr Cout k.Fmax) + 9) + 40)) := by
  have hSu := su_hSu (E := E) e k Nv a aN cs aIn ag a0S a0T a1S a1T au L0 k0 σ hIn hin hinN hNP hAin hdA hnA hcv
    hW1 hW2 hNw
  have hT := suTg_run (E := E) ρw hρ e k Nv a tS cs hcs hcw oc outA Cout (primeSet L0 k0) hO hwO hsO
  exact main_code (E := E) ρw hρ hT0 aIn ag a0S a0T a1S a1T au cap M t Kp Lv Kv aN (suCode aIn au) suJ tgO _ _
    (suTg oc) (suPre E e k Nv a cs) (suTrun E.w e k Nv a tS outA) body hbody L0 k0 R K0 σ hWF hSu
    (suCode_tpN aIn au) hT (suPre_hPs e k Nv a cs) (suTg_tpJ oc hwO) (suTg_tpN oc hwO) (suTg_tpV oc hwO)
    suJ_ne.1 suJ_ne.2.1 suJ_ne.2.2 d01 d02 d03 d12 d13 d23 dg0 dg1 dg2 dg3 di0 di1 di2 di3 dig hTM hMw hcpw hcA hnA
    hKp hn4 h0 h1 hN hkN hK' hCap hM hxT hin hKv hNv hLv hVM hVL hVK hVn hw hNw hKw hBw hRw hRB hρw hA hB hR hK htN

end

end SS.Fast.Impl.HL
