import Submission.Fast.HL.TgMain

/-!
# Setup pieces: `TgtPre` moves along with the registers and arrays it reads

`suPR` lists the registers `TgtPre` reads, `suPA` its arrays; `TgtPre.su_congr` transfers it to any state that
agrees with the old one on them.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-- The registers `TgtPre` reads, besides those of `tgCkR`. -/
def suPL : List ℕ := [zqW, zqCap, zqH, zqT, zqt, afN, apN, apK, apm, atH1, atLc, aqA, aqB, aqR, svF, svQ, svL,
  svB, svN, svP, svn, svMk, tgNn]

/-- The registers `TgtPre` reads. -/
def suPR (y : ℕ) : Prop := tgCkR y ∨ y ∈ suPL

/-- The arrays `TgtPre` reads. -/
def suPA (a : ℕ) : Prop := tgCkA a ∨ a = zaWb ∨ a = zaWc ∨ a = zaBal

instance : DecidablePred suPR := fun y => by unfold suPR tgCkR; infer_instance
instance : DecidablePred suPA := fun a => by unfold suPA tgCkA; infer_instance

theorem suPR_lt (y : ℕ) (h : suPR y) : 510 ≤ y ∧ y ≤ 1720 ∨ (700 ≤ y ∧ y ≤ 702) := by
  rcases h with h | h
  · unfold tgCkR at h; omega
  · simp only [suPL, List.mem_cons, List.not_mem_nil, or_false] at h; omega

theorem suPR_iff (y : ℕ) : suPR y ↔ (y = 700 ∨ y = 701 ∨ y = 702 ∨ y = 1009 ∨ y = 1122 ∨ y = 1102 ∨ y = 1106 ∨
    y = 1202 ∨ y = 1204 ∨ y = 904 ∨ y = 1218 ∨ y = 1219 ∨ y = 1205 ∨ y = 1206 ∨ y = 1208 ∨ y = 903 ∨ y = 907 ∨
    y = 908 ∨ (510 ≤ y ∧ y ≤ 514)) ∨ y ∈ [1410, 1411, 1412, 1413, 1414, 1315, 1320, 1321, 1330, 1361, 1362,
    1340, 1341, 1343, 1712, 1713, 1714, 1715, 1716, 1717, 1718, 1720, 1701] := Iff.rfl

section
variable {E : Env} {P : ℕ} [NeZero P] {q d s n : ℕ} {e : Fin n ≃ Co q d s} {F L : ℕ} {c : Fin n → ℤ}
  {N MM K Kb Lc CL CD HB m h cap W L' k' Ka Lc2 R Ntr Fmax : ℕ}

theorem oKeep.su_congr {t T : ℤ} {σ τ : St} (H : oKeep E m h cap W c P t T σ)
    (hr : ∀ y, suPR y → τ.reg y = σ.reg y) (ha : ∀ a, suPA a → τ.arr a = σ.arr a) :
    oKeep E m h cap W c P t T τ := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := H
  have r : ∀ y, y ∈ suPL → τ.reg y = σ.reg y := fun y hy => hr y (.inr hy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun k hk => ?_⟩
  · rw [r _ (by simp [suPL])]; exact k1
  · rw [r _ (by simp [suPL])]; exact k2
  · rw [r _ (by simp [suPL])]; exact k3
  · rw [r _ (by simp [suPL])]; exact k4
  · rw [r _ (by simp [suPL])]; exact k5
  · rw [r _ (by simp [suPL])]; exact k6
  · rw [ha _ (by simp [suPA])]; exact k7 i hi
  · rw [ha _ (by simp [suPA])]; exact k8 i hi
  · rw [ha _ (by simp [suPA])]; exact k9 k hk

/-- **`TgtPre` transfers** to a state agreeing on the registers and arrays it reads. -/
theorem TgtPre.su_congr {σ τ : St} (H : TgtPre E P e F L c N MM K Kb Lc CL CD HB m h cap W L' k' Ka Lc2 R Ntr Fmax σ)
    (hr : ∀ y, suPR y → τ.reg y = σ.reg y) (ha : ∀ a, suPA a → τ.arr a = σ.arr a) :
    TgtPre E P e F L c N MM K Kb Lc CL CD HB m h cap W L' k' Ka Lc2 R Ntr Fmax τ := by
  have r : ∀ y, y ∈ suPL → τ.reg y = σ.reg y := fun y hy => hr y (.inr hy)
  obtain ⟨ρ0, σ0, I0, h1, h2⟩ := H.ck
  obtain ⟨t0, T0, K0⟩ := H.kp
  exact
  { G := H.G, G2 := H.G2
    ck := ⟨ρ0, σ0, I0, fun y hy a1 a2 a3 a4 => by rw [hr y (.inl hy)]; exact h1 y hy a1 a2 a3 a4,
      fun a ha' => by rw [ha a (.inl ha')]; exact h2 a ha'⟩
    kp := ⟨t0, T0, K0.su_congr hr ha⟩
    p_N := by rw [r _ (by simp [suPL])]; exact H.p_N
    p_K := by rw [r _ (by simp [suPL])]; exact H.p_K
    p_m := by rw [r _ (by simp [suPL])]; exact H.p_m
    p_H := by rw [r _ (by simp [suPL])]; exact H.p_H
    p_Lc := by rw [r _ (by simp [suPL])]; exact H.p_Lc
    p_qA := by rw [r _ (by simp [suPL])]; exact H.p_qA
    p_qB := by rw [r _ (by simp [suPL])]; exact H.p_qB
    p_qR := by rw [r _ (by simp [suPL])]; exact H.p_qR
    v_F := by rw [r _ (by simp [suPL])]; exact H.v_F
    v_Q := by rw [r _ (by simp [suPL])]; exact H.v_Q
    v_L := by rw [r _ (by simp [suPL])]; exact H.v_L
    v_B := by rw [r _ (by simp [suPL])]; exact H.v_B
    v_N := by rw [r _ (by simp [suPL])]; exact H.v_N
    v_P := by rw [r _ (by simp [suPL])]; exact H.v_P
    v_n := by rw [r _ (by simp [suPL])]; exact H.v_n
    v_Mk := by rw [r _ (by simp [suPL])]; exact H.v_Mk
    v_Nn := by rw [r _ (by simp [suPL])]; exact H.v_Nn
    n_nw := H.n_nw, n_mn := H.n_mn, n_Kw := H.n_Kw, n_ρw := H.n_ρw, n_hw := H.n_hw, n_Lcw := H.n_Lcw,
    n_bh := H.n_bh, n_bhw := H.n_bhw, n_L1 := H.n_L1, n_Lk := H.n_Lk, n_Lkw := H.n_Lkw, n_Bw := H.n_Bw,
    n_Rw := H.n_Rw, n_RB := H.n_RB, n_Nw := H.n_Nw, n_capF := H.n_capF, n_nP := H.n_nP, n_nF := H.n_nF,
    n_AM := H.n_AM, v_w := H.v_w, v_Aw := H.v_Aw, v_Pw := H.v_Pw, v_Z := H.v_Z }

/-- Setting a register `TgtPre` does not read keeps it. -/
theorem TgtPre.su_set {σ : St} (H : TgtPre E P e F L c N MM K Kb Lc CL CD HB m h cap W L' k' Ka Lc2 R Ntr Fmax σ)
    (y v : ℕ) (hy : ¬ suPR y) :
    TgtPre E P e F L c N MM K Kb Lc CL CD HB m h cap W L' k' Ka Lc2 R Ntr Fmax (σ.set y v) :=
  H.su_congr (fun y' hy' => by simp only [St.set_reg]; rw [if_neg (fun h : y' = y => hy (h ▸ hy'))]) (fun _ _ => rfl)

end

end SS.Fast.Impl.HL
