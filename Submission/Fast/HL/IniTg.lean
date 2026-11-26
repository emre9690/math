import Submission.Fast.HL.IniPre
import Submission.Fast.Numbers.Par

/-!
# Init routine, part 4: the registers the main code reads

`iniL` sets every register that `SuIn` and the initial-state hypotheses of `sp_main` / `main_code` name, from the
counts `IniCtx` leaves (registers 2000–2212). `iniTg_den`: the block's meaning, `IniTg` (the values), cost
`iniCostL iniL` (a constant).
-/

open SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

def iniP2 (e : Ex) : Ex := .bin .shl (.k 1) e
def iniELp : Ex := .bin .div (.bin .mul (.k 47) (.r 2210)) (.k 100)
def iniEKp : Ex := .bin .add (.r 2201) (.k 3)
def iniELk : Ex := .bin .add iniELp iniEKp
def iniEF : Ex := .bin .div (.bin .mul (.k 8) (.r 2000)) (.k 5)
def iniEL : Ex := .bin .div (.bin .mul (.k 8) (.r 2000)) (.k 5)
def iniELc : Ex := .bin .add (.bin .mul (.k 2) (.r 2000)) (.k 1)
def iniECw : Ex := .bin .add (.bin .mul (.r 2000) (.r 2202)) (.k 1)
def iniEL0 : Ex := .bin .add (.bin .div (.bin .mul (.k 5003) (.r 2000)) (.k 10000)) (.k 1)
def iniEK0 : Ex := .bin .add iniEL0 iniEKp
def iniECap : Ex := iniP2 (.bin .add (.bin .div (.bin .mul (.k 4999) (.r 2000)) (.k 10000)) (.k 1))
def iniENc : Ex := iniP2 (.bin .add (.bin .div (.bin .mul (.k 4873) (.r 2000)) (.k 10000)) (.k 1))
def iniEEx : Ex := .bin .add (.bin .add (.bin .add (.bin .add (.bin .div (.bin .mul (.k 4999) (.r 2000)) (.k 10000))
  (.k 1)) (.bin .add (.bin .div (.bin .mul (.k 4) (.r 2000)) (.k 1048576)) (.k 1))) (.r 2206)) (.k 2)
def iniECL : Ex := .bin .mul (.bin .mul (.r 2209) (iniP2 (.bin .add (.bin .div (.r 2000) (.k 1048576)) (.k 1))))
  (iniP2 iniEEx)
def iniEDB : Ex := .bin .shl (.bin .mul (.r 2206) (.r 2205)) (.bin .mul (.k 2) (.r 2205))
def iniEW2 : Ex := .bin .add (.bin .mul iniECw (.bin .add (.bin .add (.r 2204) (.r 2005)) (.k 2))) (iniP2 iniELk)
def iniER : Ex := iniP2 (.bin .add (.bin .div iniELk (.k 2)) (.k 1))
def iniER0 : Ex := iniP2 (.bin .add (.bin .div iniEK0 (.k 2)) (.k 1))
def iniEFH : Ex := .bin .add (.bin .shr (.bin .sub (.k 0) (.k 1)) (.k 1)) (.k 1)
def iniEN6 : Ex := .bin .mul (.bin .mul (.bin .mul (.bin .mul (.bin .mul (.r 2000) (.r 2000)) (.r 2000)) (.r 2000))
  (.r 2000)) (.r 2000)
def iniECap0 : Ex := iniP2 (.bin .sub (.bin .sub (.r 2000) (.bin .div (.r 2000) (.k 2))) (.bin .div (.r 2000) (.k 111)))
def iniEMk : Ex := .bin .sub (iniP2 (.r 2000)) (.k 1)
def iniERq : Ex := iniP2 (.bin .mul (.bin .mul (.k 2) (.r 2205)) (.r 2206))

/-- The register block. -/
def iniL : List (ℕ × Ex) :=
  [(700, .r 2206), (701, .r 2205), (702, .r 2000), (1009, iniECL), (1122, .r 2000), (1102, iniERq),
   (1106, .r 2000), (1202, iniENc), (1204, .r 2000), (904, iniELc),
   (1218, iniP2 (.bin .mul (.k 2) (.r 2000))), (1219, iniECL), (1205, .r 2000), (1206, .bin .mul (.r 2209) iniEDB),
   (1208, .r 2209), (903, iniEDB), (908, .r 2000), (1411, iniECap), (1412, .r 2211), (1413, .k 0), (1414, .k 0),
   (1315, .r 2000), (1320, .r 2000), (1321, .bin .mul (.r 2000) (.r 2000)), (1330, .r 2210), (1361, .r 2212),
   (1362, .r 2000), (1901, iniP2 iniELp), (1902, iniP2 iniELk), (1903, iniER), (1904, .bin .mul (.k 2) (.r 2000)), (1905, iniEW2),
   (1910, iniECw), (1900, .bin .mul iniECw (.r 2005)), (1712, iniEF), (1713, iniP2 iniEF), (1714, iniEL),
   (1715, iniELc), (1716, iniEN6), (1718, .r 2000), (1720, iniEMk), (1701, .r 2000),
   (510, iniEF), (511, iniP2 iniEF), (512, iniEFH), (513, iniEL),
   (132, .r 2000), (100, .r 2000), (72, .r 2000), (134, iniECap0), (135, .bin .add (.r 2204) (.k 1)), (126, .r 2005),
   (1803, .bin .add (.r 2202) (.k 1)), (1804, .bin .add (.r 2203) (.k 1)), (1805, .r 2000), (1806, .r 2000),
   (1807, iniP2 iniEL0), (1808, iniP2 iniEK0), (1809, iniER0), (1810, .bin .mul (.r 2000) (.r 2000)),
   (1801, iniECw)]

/-- The prime-stage bound `R`. -/
def iniR0 (n : ℕ) : ℕ := 2 ^ ((5003 * n / 10000 + 1 + (Nat.log2 n + 3)) / 2 + 1)

/-- The alias-stage bound `R`. -/
def iniRa (n : ℕ) : ℕ := 2 ^ (iniLk n / 2 + 1)

/-- The values the block leaves. -/
structure IniTg (E : Env) (n t S : ℕ) (τ : St) : Prop where
  t_q : τ.reg 700 = n / iniD n
  t_d : τ.reg 701 = iniD n
  t_nn : τ.reg 702 = n
  t_CL : τ.reg 1009 = (SS.Fast.Numbers.par n).capL
  t_vn : τ.reg 1122 = n
  t_Rq : τ.reg 1102 = Rmax (iniD n) ^ (n / iniD n)
  t_Kb : τ.reg 1106 = n
  t_N : τ.reg 1202 = 2 ^ (4873 * n / 10000 + 1)
  t_K : τ.reg 1204 = n
  t_Lc : τ.reg 904 = 2 * n + 1
  t_MM : τ.reg 1218 = 2 ^ (2 * n)
  t_CD : τ.reg 1219 = (SS.Fast.Numbers.par n).capD
  t_nc : τ.reg 1205 = n
  t_nl : τ.reg 1206 = nLI (n / iniD n) (iniD n)
  t_np : τ.reg 1208 = nPat (n / iniD n) (iniD n)
  t_br : τ.reg 903 = Rmax (iniD n) * (n / iniD n * iniD n)
  t_kr : τ.reg 908 = n
  t_cap : τ.reg 1411 = 2 ^ (4999 * n / 10000 + 1)
  t_H : τ.reg 1412 = n / 2000
  t_T : τ.reg 1413 = 0
  t_tt : τ.reg 1414 = 0
  t_oN : τ.reg 1315 = n
  t_pN : τ.reg 1320 = n
  t_pK : τ.reg 1321 = n ^ 2
  t_pm : τ.reg 1330 = 2 * (n / 2000)
  t_pH : τ.reg 1361 = n / 2000 + 1
  t_pLc : τ.reg 1362 = n
  t_sA : τ.reg 1901 = 2 ^ (47 * (2 * (n / 2000)) / 100)
  t_sB : τ.reg 1902 = 2 ^ (47 * (2 * (n / 2000)) / 100 + (Nat.log2 n + 3))
  t_sR : τ.reg 1903 = iniRa n
  t_sW1 : τ.reg 1904 = 2 * n
  t_sW2 : τ.reg 1905 = iniW2 n t S
  t_sCw : τ.reg 1910 = n * (30 * n) + 1
  t_sCs : τ.reg 1900 = (n * (30 * n) + 1) * t
  t_vF : τ.reg 1712 = 8 * n / 5
  t_vQ : τ.reg 1713 = 2 ^ (8 * n / 5)
  t_vL : τ.reg 1714 = 8 * n / 5
  t_vB : τ.reg 1715 = 2 * n + 1
  t_vN : τ.reg 1716 = n ^ 6
  t_vn2 : τ.reg 1718 = n
  t_vMk : τ.reg 1720 = 2 ^ n - 1
  t_vNn : τ.reg 1701 = n
  t_fF : τ.reg 510 = 8 * n / 5
  t_fQ : τ.reg 511 = 2 ^ (8 * n / 5)
  t_fH : τ.reg 512 = 2 ^ (E.w - 1)
  t_fL : τ.reg 513 = 8 * n / 5
  t_eN : τ.reg 132 = n
  t_kN : τ.reg 100 = n
  t_uK : τ.reg 72 = n
  t_eCap : τ.reg 134 = 2 ^ (n - n / 2 - n / 111)
  t_eM : τ.reg 135 = S + 1
  t_xT : τ.reg 126 = t
  t_VM : τ.reg 1803 = 30 * n + 1
  t_VL : τ.reg 1804 = Nat.log2 (30 * n) + 1
  t_VK : τ.reg 1805 = n
  t_Vn : τ.reg 1806 = n
  t_tA : τ.reg 1807 = 2 ^ (5003 * n / 10000 + 1)
  t_tB : τ.reg 1808 = 2 ^ (5003 * n / 10000 + 1 + (Nat.log2 n + 3))
  t_tR : τ.reg 1809 = iniR0 n
  t_tK : τ.reg 1810 = n ^ 2
  t_tN : τ.reg 1801 = n * (30 * n) + 1

section
variable {E : Env}

theorem ini_cn {n c : ℕ} (h : 64 ≤ n) (hc : c ≤ 2 ^ 30) : c * n ≤ n ^ 6 := by
  have : c ≤ n ^ 5 := le_trans hc (le_trans (by norm_num) (Nat.pow_le_pow_left h 5))
  calc c * n ≤ n ^ 5 * n := Nat.mul_le_mul_right _ this
    _ = n ^ 6 := by ring

theorem ini_lg {n : ℕ} (h : 64 ≤ n) : 6 ≤ Nat.log2 n ∧ Nat.log2 n + 12 ≤ n := by
  have h6 : 6 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).2 (by simpa using h)
  refine ⟨h6, ?_⟩
  have hp := Nat.log2_self_le (n := n) (by omega)
  have e : 2 ^ Nat.log2 n = 2 ^ (Nat.log2 n - 6) * 64 := by
    rw [show (64 : ℕ) = 2 ^ 6 by rfl, ← pow_add]; congr 1; omega
  have hl : Nat.log2 n - 6 < 2 ^ (Nat.log2 n - 6) := Nat.lt_two_pow_self
  omega

theorem ini_n2 {n : ℕ} (h : 64 ≤ n) : n * (30 * n) + 1 ≤ n ^ 6 := by
  have h4 : 31 ≤ n ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h 4)
  have : n * (30 * n) + 1 ≤ n ^ 2 * 31 := by nlinarith
  calc n * (30 * n) + 1 ≤ n ^ 2 * 31 := this
    _ ≤ n ^ 2 * n ^ 4 := Nat.mul_le_mul_left _ h4
    _ = n ^ 6 := by ring

theorem ini_ev_FH (σ : St) (hw : 1 ≤ E.w) : ev E σ iniEFH = 2 ^ (E.w - 1) := by
  have hp : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  generalize hP : 2 ^ (E.w - 1) = P at hp
  have h1 : 1 ≤ P := hP ▸ Nat.one_le_two_pow
  have v_s : ev E σ (.bin .sub (.k 0) (.k 1)) = 2 * P - 1 := by
    simp only [ev, opv, hp, Nat.zero_mod]
    rw [Nat.mod_eq_of_lt (show 1 < 2 * P by omega), Nat.mod_eq_of_lt (show 2 * P - 1 + 0 < 2 * P by omega)]
    rfl
  have hs : (2 * P - 1) >>> 1 = P - 1 := by rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
  have v_r : ev E σ (.bin .shr (.bin .sub (.k 0) (.k 1)) (.k 1)) = P - 1 := by
    rw [ini_ev_shr v_s (ev_k (by rw [hp]; omega)), hs]
  rw [iniEFH, ev_add v_r (ev_k (by rw [hp]; omega)) (by rw [hp]; omega)]; omega

theorem iniTg_den (σ : St) (n t S : ℕ) (F : IniFit E n t S) (hCL : (SS.Fast.Numbers.par n).capL < 2 ^ E.w)
    (r0 : σ.reg 2000 = n) (r5 : σ.reg 2005 = t) (r1 : σ.reg 2201 = Nat.log2 n) (r2 : σ.reg 2202 = 30 * n)
    (r3 : σ.reg 2203 = Nat.log2 (30 * n)) (r4 : σ.reg 2204 = S) (rd : σ.reg 2205 = iniD n)
    (rq : σ.reg 2206 = n / iniD n) (rp : σ.reg 2209 = nPat (n / iniD n) (iniD n)) (rm : σ.reg 2210 = 2 * (n / 2000))
    (rh : σ.reg 2211 = n / 2000) (rh1 : σ.reg 2212 = n / 2000 + 1) :
    den E (iniAsgL iniL) σ = (.ok (iniSetL E σ σ iniL), iniCostL iniL) ∧ IniTg E n t S (iniSetL E σ σ iniL) := by
  have ok : iniOkL (iniL.map Prod.fst) iniL = true := by decide +kernel
  have nd : (iniL.map Prod.fst).Nodup := by decide +kernel
  refine ⟨iniAsgL_den σ (iniL.map Prod.fst) iniL σ (iniOkL_mem ok) (fun _ _ => rfl)
    (fun p hp => List.mem_map_of_mem hp), ?_⟩
  have V : ∀ x e v, iniL.lookup x = some e → ev E σ e = v → v < 2 ^ E.w → (iniSetL E σ σ iniL).reg x = v :=
    fun x e v hl he hv => by rw [iniSetL_lookup σ x e iniL σ nd hl, he, Nat.mod_eq_of_lt hv]
  -- bounds
  have hn64 := F.n64
  have hw2 : 2 * n < E.w := (Nat.pow_lt_pow_iff_right (by norm_num)).1 F.MM
  have hP : ∀ x ≤ 2 * n, 2 ^ x < 2 ^ E.w := fun x hx => ini_pow_lt hx F.MM
  have h6 : ∀ x ≤ n ^ 6, x < 2 ^ E.w := fun x hx => lt_of_le_of_lt hx F.n6
  have hk : ∀ v ≤ 2 ^ 30, v < 2 ^ E.w := fun v hv => lt_of_le_of_lt hv (hP 30 (by omega))
  have hnw : n < 2 ^ E.w := h6 n (le_trans (by omega) (ini_cn (c := 1) hn64 (by norm_num)))
  obtain ⟨hl6, hl12⟩ := ini_lg hn64
  have hsm : ∀ x ≤ 2 * n, x < 2 ^ E.w := fun x hx => lt_of_le_of_lt hx (lt_trans hw2 Nat.lt_two_pow_self)
  have hW := F.W2
  have hCw6 : n * (30 * n) + 1 ≤ n ^ 6 := ini_n2 hn64
  have hW2a : (n * (30 * n) + 1) * (S + t + 2) ≤ iniW2 n t S := Nat.le_add_right _ _
  have hSt : S + t + 2 ≤ (n * (30 * n) + 1) * (S + t + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have hM3 := F.M3
  have hCc : Cc (iniD n) ≤ M3 (iniD n) := ini_Cc_le_M3 _
  have h2d : 2 * iniD n ≤ Cc (iniD n) := by unfold Cc; omega
  have hnP1 : 1 ≤ nPat (n / iniD n) (iniD n) := by
    unfold nPat; exact Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  -- registers
  have v_0 : ev E σ (.r 2000) = n := ev_r' r0 hnw
  have v_5 : ev E σ (.r 2005) = t := ev_r' r5 (by omega)
  have v_1 : ev E σ (.r 2201) = Nat.log2 n := ev_r' r1 (by omega)
  have v_2 : ev E σ (.r 2202) = 30 * n := ev_r' r2 (h6 _ (ini_cn hn64 (by norm_num)))
  have v_3 : ev E σ (.r 2203) = Nat.log2 (30 * n) := ev_r' r3 (lt_of_le_of_lt (Nat.log2_le_self _)
    (h6 _ (ini_cn hn64 (by norm_num))))
  have v_4 : ev E σ (.r 2204) = S := ev_r' r4 (by omega)
  have v_d : ev E σ (.r 2205) = iniD n := ev_r' rd (by omega)
  have v_q : ev E σ (.r 2206) = n / iniD n := ev_r' rq (lt_of_le_of_lt (Nat.div_le_self _ _) hnw)
  have v_p : ev E σ (.r 2209) = nPat (n / iniD n) (iniD n) := ev_r' rp F.nP
  have v_m : ev E σ (.r 2210) = 2 * (n / 2000) := ev_r' rm (by omega)
  have v_h : ev E σ (.r 2211) = n / 2000 := ev_r' rh (by omega)
  have v_h1 : ev E σ (.r 2212) = n / 2000 + 1 := ev_r' rh1 (by omega)
  have v_k : ∀ v ≤ 2 ^ 30, ev E σ (.k v) = v := fun v hv => ev_k (hk v hv)
  -- the shared pieces
  have v_Lp : ev E σ iniELp = 47 * (2 * (n / 2000)) / 100 :=
    ev_div (ev_mul (v_k 47 (by norm_num)) v_m (h6 _ (le_trans (by omega) (ini_cn (c := 47) hn64 (by norm_num)))))
      (v_k 100 (by norm_num))
  have v_Kp : ev E σ iniEKp = Nat.log2 n + 3 := ev_add v_1 (v_k 3 (by norm_num)) (by omega)
  have v_Lk : ev E σ iniELk = iniLk n := ev_add v_Lp v_Kp (hsm _ (show 47 * (2 * (n / 2000)) / 100 + (Nat.log2 n + 3) ≤ 2 * n by omega))
  have hLk : iniLk n ≤ 2 * n := by unfold iniLk; omega
  have v_F : ev E σ iniEF = 8 * n / 5 :=
    ev_div (ev_mul (v_k 8 (by norm_num)) v_0 (h6 _ (ini_cn hn64 (by norm_num)))) (v_k 5 (by norm_num))
  have v_L : ev E σ iniEL = 8 * n / 5 := v_F
  have hLcw : 2 * n + 1 < 2 ^ E.w := lt_of_le_of_lt (Nat.succ_le_of_lt hw2) Nat.lt_two_pow_self
  have v_2n : ev E σ (.bin .mul (.k 2) (.r 2000)) = 2 * n := ev_mul (v_k 2 (by norm_num)) v_0 (hsm _ le_rfl)
  have v_Lc : ev E σ iniELc = 2 * n + 1 := ev_add v_2n (v_k 1 (by norm_num)) hLcw
  have v_Cw : ev E σ iniECw = n * (30 * n) + 1 :=
    ev_add (ev_mul v_0 v_2 (h6 _ (by omega))) (v_k 1 (by norm_num)) (h6 _ hCw6)
  have v_L0 : ev E σ iniEL0 = 5003 * n / 10000 + 1 :=
    ev_add (ev_div (ev_mul (v_k 5003 (by norm_num)) v_0 (h6 _ (ini_cn hn64 (by norm_num)))) (v_k 10000 (by norm_num)))
      (v_k 1 (by norm_num)) (hsm _ (by omega))
  have v_K0 : ev E σ iniEK0 = 5003 * n / 10000 + 1 + (Nat.log2 n + 3) := ev_add v_L0 v_Kp (hsm _ (show 5003 * n / 10000 + 1 + (Nat.log2 n + 3) ≤ 2 * n by omega))
  have v_X : ev E σ (.bin .add (.bin .div (.bin .mul (.k 4999) (.r 2000)) (.k 10000)) (.k 1)) = 4999 * n / 10000 + 1 :=
    ev_add (ev_div (ev_mul (v_k 4999 (by norm_num)) v_0 (h6 _ (ini_cn hn64 (by norm_num)))) (v_k 10000 (by norm_num)))
      (v_k 1 (by norm_num)) (hsm _ (by omega))
  have v_Y : ev E σ (.bin .add (.bin .div (.bin .mul (.k 4) (.r 2000)) (.k 1048576)) (.k 1)) = 4 * n / 2 ^ 20 + 1 :=
    ev_add (ev_div (ev_mul (v_k 4 (by norm_num)) v_0 (h6 _ (ini_cn hn64 (by norm_num)))) (v_k 1048576 (by norm_num)))
      (v_k 1 (by norm_num)) (hsm _ (by omega))
  -- capL
  have hCLe : (SS.Fast.Numbers.par n).capL = nPat (n / iniD n) (iniD n) * 2 ^ (n / 2 ^ 20 + 1) *
      2 ^ (4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + n / iniD n + 2) := by
    rw [SS.Fast.Numbers.par_capL]; rfl
  generalize hX : 4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + n / iniD n + 2 = X at hCLe
  have hA1 : 1 ≤ nPat (n / iniD n) (iniD n) * 2 ^ (n / 2 ^ 20 + 1) := le_trans hnP1 (Nat.le_mul_of_pos_right _
    (by positivity))
  have hXw : 2 ^ X < 2 ^ E.w := lt_of_le_of_lt (by rw [hCLe]; exact Nat.le_mul_of_pos_left _ (by omega)) hCL
  have hAw : nPat (n / iniD n) (iniD n) * 2 ^ (n / 2 ^ 20 + 1) < 2 ^ E.w :=
    lt_of_le_of_lt (by rw [hCLe]; exact Nat.le_mul_of_pos_right _ (by positivity)) hCL
  have v_Ex : ev E σ iniEEx = X := by
    have hXl : X < 2 ^ E.w := lt_trans Nat.lt_two_pow_self hXw
    rw [iniEEx, ev_add (ev_add (ev_add v_X v_Y (lt_of_le_of_lt (by omega) hXl)) v_q (lt_of_le_of_lt (by omega) hXl))
      (v_k 2 (by norm_num)) (by omega), ← hX]
  have v_CL : ev E σ iniECL = (SS.Fast.Numbers.par n).capL := by
    have v_A : ev E σ (.bin .add (.bin .div (.r 2000) (.k 1048576)) (.k 1)) = n / 2 ^ 20 + 1 :=
      ev_add (ev_div v_0 (v_k 1048576 (by norm_num))) (v_k 1 (by norm_num)) (hsm _ (by omega))
    simp only [iniECL, iniP2]; rw [ev_mul (ev_mul v_p (ini_ev_p2 v_A (hP _ (by omega))) hAw) (ini_ev_p2 v_Ex hXw) (by rw [← hCLe]; exact hCL),
      hCLe]
  -- Rmax and the pattern sizes
  have hDw : 2 * iniD n < 2 ^ E.w := by omega
  have v_2d : ev E σ (.bin .mul (.k 2) (.r 2205)) = 2 * iniD n := ev_mul (v_k 2 (by norm_num)) v_d hDw
  have hRq : Rmax (iniD n) ^ (n / iniD n) = 2 ^ (2 * iniD n * (n / iniD n)) := by unfold Rmax; rw [← pow_mul]
  have v_Rq : ev E σ iniERq = Rmax (iniD n) ^ (n / iniD n) := by
    have hw' : 2 ^ (2 * iniD n * (n / iniD n)) < 2 ^ E.w := by rw [← hRq]; exact F.Rq
    simp only [iniERq, iniP2]; rw [ini_ev_p2 (ev_mul v_2d v_q (lt_trans Nat.lt_two_pow_self hw')) hw', hRq]
  have hqd : n / iniD n * iniD n ≤ n := Nat.div_mul_le_self _ _
  have hBr : Rmax (iniD n) * (n / iniD n * iniD n) < 2 ^ E.w := lt_of_le_of_lt
    (by unfold nLI; exact Nat.le_mul_of_pos_left _ (by omega)) F.nL
  have v_DB : ev E σ iniEDB = Rmax (iniD n) * (n / iniD n * iniD n) := by
    rw [iniEDB, ev_shl (ev_mul v_q v_d (by omega)) v_2d (by unfold Rmax at hBr; rw [mul_comm]; exact hBr)]
    unfold Rmax; ring
  have v_NL : ev E σ (.bin .mul (.r 2209) iniEDB) = nLI (n / iniD n) (iniD n) := by
    rw [ev_mul v_p v_DB (by have := F.nL; unfold nLI at this; exact this)]; rfl
  -- the window
  have hLkw : 2 ^ iniLk n < 2 ^ E.w := hP _ hLk
  have v_W2 : ev E σ iniEW2 = iniW2 n t S := by
    simp only [iniEW2, iniP2]; rw [ev_add (ev_mul v_Cw (ev_add (ev_add v_4 v_5 (by omega)) (v_k 2 (by norm_num)) (by omega)) (by omega))
      (ini_ev_p2 v_Lk hLkw) hW]; rfl
  -- fH
  have v_FH : ev E σ iniEFH = 2 ^ (E.w - 1) := ini_ev_FH σ (by omega)
  have v_0' : ev E σ (.r 2000) = n ^ 1 := by rw [pow_one]; exact v_0
  have pw : ∀ a k, ev E σ a = n ^ k → k + 1 ≤ 6 → ev E σ (.bin .mul a (.r 2000)) = n ^ (k + 1) :=
    fun a k ha hk => by
      rw [ev_mul ha v_0 (by rw [← pow_succ]; exact h6 _ (Nat.pow_le_pow_right (by omega) hk)), pow_succ]
  have v_N6 : ev E σ iniEN6 = n ^ 6 := by
    rw [iniEN6]
    exact pw _ 5 (pw _ 4 (pw _ 3 (pw _ 2 (pw _ 1 v_0' (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num))
      (by norm_num)
  have hnn : n * n = n ^ 2 := by ring
  have hn2 : n * n < 2 ^ E.w := h6 _ (by rw [hnn]; exact Nat.pow_le_pow_right (by omega) (by norm_num))
  -- the cap of the preliminary search
  have v_Cap0 : ev E σ iniECap0 = 2 ^ (n - n / 2 - n / 111) := by
    have v_s1 : ev E σ (.bin .sub (.r 2000) (.bin .div (.r 2000) (.k 2))) = n - n / 2 :=
      ev_sub v_0 (ev_div v_0 (v_k 2 (by norm_num))) (by omega) hnw
    exact ini_ev_p2 (ev_sub v_s1 (ev_div v_0 (v_k 111 (by norm_num))) (by omega) (by omega)) (hP _ (by omega))
  have hR0 : (5003 * n / 10000 + 1 + (Nat.log2 n + 3)) / 2 + 1 ≤ 2 * n := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact V _ _ _ rfl v_q (lt_of_le_of_lt (Nat.div_le_self _ _) hnw)
  · exact V _ _ _ rfl v_d (by omega)
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl v_CL hCL
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl v_Rq F.Rq
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl (ini_ev_p2 (ev_add (ev_div (ev_mul (v_k 4873 (by norm_num)) v_0 (h6 _ (ini_cn hn64 (by norm_num))))
      (v_k 10000 (by norm_num))) (v_k 1 (by norm_num)) (hsm _ (by omega))) (hP _ (by omega))) (hP _ (by omega))
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl v_Lc hLcw
  · exact V _ _ _ rfl (ini_ev_p2 (ev_mul (v_k 2 (by norm_num)) v_0 (lt_trans hw2 Nat.lt_two_pow_self)) F.MM) F.MM
  · exact V _ _ _ rfl (v_CL.trans (by rw [SS.Fast.Numbers.par_capD, SS.Fast.Numbers.par_capL]))
      (by rw [SS.Fast.Numbers.par_capD, ← SS.Fast.Numbers.par_capL]; exact hCL)
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl v_NL F.nL
  · exact V _ _ _ rfl v_p F.nP
  · exact V _ _ _ rfl v_DB hBr
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl (ini_ev_p2 v_X (hP _ (by omega))) (hP _ (by omega))
  · exact V _ _ _ rfl v_h (by omega)
  · exact V _ _ _ rfl (v_k 0 (by norm_num)) (by omega)
  · exact V _ _ _ rfl (v_k 0 (by norm_num)) (by omega)
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl (by rw [← hnn]; exact ev_mul v_0 v_0 hn2) (by rw [← hnn]; exact hn2)
  · exact V _ _ _ rfl v_m (by omega)
  · exact V _ _ _ rfl v_h1 (by omega)
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl (ini_ev_p2 v_Lp (hP _ (by omega))) (hP _ (by omega))
  · exact V _ _ _ rfl (ini_ev_p2 v_Lk hLkw) hLkw
  · exact V _ _ _ rfl (ini_ev_p2 (ev_add (ev_div v_Lk (v_k 2 (by norm_num))) (v_k 1 (by norm_num)) (hsm _ (by omega)))
      (hP _ (by omega))) (hP _ (by omega))
  · exact V _ _ _ rfl v_2n (hsm _ le_rfl)
  · exact V _ _ _ rfl v_W2 hW
  · exact V _ _ _ rfl v_Cw (h6 _ hCw6)
  · exact V _ _ _ rfl (ev_mul v_Cw v_5 (by
      have : (n * (30 * n) + 1) * t ≤ (n * (30 * n) + 1) * (S + t + 2) := Nat.mul_le_mul_left _ (by omega)
      omega)) (by
      have : (n * (30 * n) + 1) * t ≤ (n * (30 * n) + 1) * (S + t + 2) := Nat.mul_le_mul_left _ (by omega)
      omega)
  · exact V _ _ _ rfl v_F (hsm _ (by omega))
  · exact V _ _ _ rfl (ini_ev_p2 v_F (hP _ (by omega))) (hP _ (by omega))
  · exact V _ _ _ rfl v_L (by omega)
  · exact V _ _ _ rfl v_Lc hLcw
  · exact V _ _ _ rfl v_N6 F.n6
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl (ev_sub (ini_ev_p2 v_0 (hP _ (by omega))) (v_k 1 (by norm_num)) Nat.one_le_two_pow
      (hP _ (by omega))) (by have := hP n (by omega); omega)
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl v_F (hsm _ (by omega))
  · exact V _ _ _ rfl (ini_ev_p2 v_F (hP _ (by omega))) (hP _ (by omega))
  · exact V _ _ _ rfl v_FH (Nat.pow_lt_pow_right (by norm_num) (by omega))
  · exact V _ _ _ rfl v_L (by omega)
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl v_Cap0 (hP _ (by omega))
  · exact V _ _ _ rfl (ev_add v_4 (v_k 1 (by norm_num)) (lt_of_le_of_lt (show S + 1 ≤ iniW2 n t S by omega) hW))
      (lt_of_le_of_lt (show S + 1 ≤ iniW2 n t S by omega) hW)
  · exact V _ _ _ rfl v_5 (by omega)
  · exact V _ _ _ rfl (ev_add v_2 (v_k 1 (by norm_num)) (h6 _ (le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) 1) hCw6))) (h6 _ (le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) 1) hCw6))
  · exact V _ _ _ rfl (ev_add v_3 (v_k 1 (by norm_num)) (lt_of_le_of_lt (by have := Nat.log2_le_self (30 * n); have := Nat.le_mul_of_pos_left (30 * n) (show 0 < n by omega); omega)
      (h6 _ hCw6))) (lt_of_le_of_lt (by have := Nat.log2_le_self (30 * n); have := Nat.le_mul_of_pos_left (30 * n) (show 0 < n by omega); omega) (h6 _ hCw6))
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl v_0 hnw
  · exact V _ _ _ rfl (ini_ev_p2 v_L0 (hP _ (by omega))) (hP _ (by omega))
  · exact V _ _ _ rfl (ini_ev_p2 v_K0 (hP _ (by omega))) (hP _ (by omega))
  · exact V _ _ _ rfl (ini_ev_p2 (ev_add (ev_div v_K0 (v_k 2 (by norm_num))) (v_k 1 (by norm_num)) (hsm _ (by omega)))
      (hP _ hR0)) (hP _ hR0)
  · exact V _ _ _ rfl (by rw [← hnn]; exact ev_mul v_0 v_0 hn2) (by rw [← hnn]; exact hn2)
  · exact V _ _ _ rfl v_Cw (h6 _ hCw6)

end

end SS.Fast.Impl.HL
