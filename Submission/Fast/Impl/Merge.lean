import Submission.Fast.Impl.Pick

/-!
# Merging two increasing lists without repeats
-/

namespace SS.Fast.Impl

def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeD xs (y :: ys)
    else if y < x then y :: mergeD (x :: xs) ys
    else x :: mergeD xs ys
termination_by xs ys => xs.length + ys.length

theorem mergeD_nil_left (ys : List ℕ) : mergeD [] ys = ys := by unfold mergeD; rfl
theorem mergeD_nil_right (xs : List ℕ) : mergeD xs [] = xs := by cases xs <;> unfold mergeD <;> rfl
theorem mergeD_cons (x y : ℕ) (xs ys : List ℕ) : mergeD (x :: xs) (y :: ys) =
    if x < y then x :: mergeD xs (y :: ys)
    else if y < x then y :: mergeD (x :: xs) ys
    else x :: mergeD xs ys := by
  rw [mergeD]

theorem mem_mergeD (xs ys : List ℕ) (z : ℕ) : z ∈ mergeD xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs, ys using mergeD.induct with
  | case1 ys => simp [mergeD_nil_left]
  | case2 xs h => simp [mergeD_nil_right]
  | case3 x xs y ys h ih => rw [mergeD_cons, if_pos h]; simp [ih]; tauto
  | case4 x xs y ys h h' ih => rw [mergeD_cons, if_neg h, if_pos h']; simp [ih]; tauto
  | case5 x xs y ys h h' ih =>
    rw [mergeD_cons, if_neg h, if_neg h']
    have : x = y := by omega
    subst this; simp [ih]; tauto

theorem sorted_mergeD (xs ys : List ℕ) (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    (mergeD xs ys).Pairwise (· < ·) := by
  induction xs, ys using mergeD.induct with
  | case1 ys => simpa [mergeD_nil_left]
  | case2 xs h => simpa [mergeD_nil_right]
  | case3 x xs y ys h ih =>
    rw [mergeD_cons, if_pos h]
    rw [List.pairwise_cons] at hx ⊢
    refine ⟨fun z hz => ?_, ih hx.2 hy⟩
    rw [mem_mergeD] at hz
    rcases hz with hz | hz
    · exact hx.1 z hz
    · rcases List.mem_cons.mp hz with hz | hz
      · omega
      · have := (List.pairwise_cons.mp hy).1 z hz; omega
  | case4 x xs y ys h h' ih =>
    rw [mergeD_cons, if_neg h, if_pos h']
    rw [List.pairwise_cons] at hy ⊢
    refine ⟨fun z hz => ?_, ih hx hy.2⟩
    rw [mem_mergeD] at hz
    rcases hz with hz | hz
    · rcases List.mem_cons.mp hz with hz | hz
      · omega
      · have := (List.pairwise_cons.mp hx).1 z hz; omega
    · exact hy.1 z hz
  | case5 x xs y ys h h' ih =>
    rw [mergeD_cons, if_neg h, if_neg h']
    have hxy : x = y := by omega
    rw [List.pairwise_cons] at hx hy ⊢
    refine ⟨fun z hz => ?_, ih hx.2 hy.2⟩
    rw [mem_mergeD] at hz
    rcases hz with hz | hz
    · exact hx.1 z hz
    · have := hy.1 z hz; omega

theorem length_mergeD_le (xs ys : List ℕ) : (mergeD xs ys).length ≤ xs.length + ys.length := by
  induction xs, ys using mergeD.induct with
  | case1 ys => simp [mergeD_nil_left]
  | case2 xs h => simp [mergeD_nil_right]
  | case3 x xs y ys h ih => rw [mergeD_cons, if_pos h]; simp at ih ⊢; omega
  | case4 x xs y ys h h' ih => rw [mergeD_cons, if_neg h, if_pos h']; simp at ih ⊢; omega
  | case5 x xs y ys h h' ih => rw [mergeD_cons, if_neg h, if_neg h']; simp at ih ⊢; omega

end SS.Fast.Impl

namespace SS.Fast.Impl

scoped notation "mI" => (110 : ℕ)
scoped notation "mJ" => (111 : ℕ)
scoped notation "mK" => (112 : ℕ)
scoped notation "mL2" => (113 : ℕ)
scoped notation "mC" => (114 : ℕ)
scoped notation "mX" => (115 : ℕ)
scoped notation "mY" => (116 : ℕ)
scoped notation "mS" => (117 : ℕ)

def mergeBody (aS aT : ℕ) : Stmt :=
  .seq (.ld mX aS mI) (.seq (.ld mY aS mJ) (.seq (.op .add mY mY mC) (.seq
    (.ite mX mY (.seq (.st aT mK mX) (inc mI))
      (.ite mY mX (.seq (.st aT mK mY) (inc mJ)) (.seq (.st aT mK mX) (.seq (inc mI) (inc mJ)))))
    (.seq (inc mK) (.op .add mS mI mJ)))))

def outL (aT k : ℕ) (σ : St) : List ℕ := (List.range k).map (σ.arr aT)

theorem outL_succ (aT k : ℕ) (σ : St) : outL aT (k + 1) σ = outL aT k σ ++ [σ.arr aT k] := by
  simp [outL, List.range_succ]

theorem outL_setA (aT k v : ℕ) (σ : St) : outL aT (k + 1) (σ.setA aT k v) = outL aT k σ ++ [v] := by
  rw [outL_succ]; congr 1
  · simp only [outL]; refine List.map_congr_left fun t ht => ?_
    simp at ht; simp; omega
  · simp

theorem outL_congr (aT k : ℕ) (σ σ' : St) (h : σ'.arr aT = σ.arr aT) : outL aT k σ' = outL aT k σ := by
  simp [outL, h]

theorem drop_cons_getElem (A : List ℕ) (i : ℕ) (h : i < A.length) : A.drop i = A[i] :: A.drop (i + 1) :=
  List.drop_eq_getElem_cons h

theorem mergeD_emitX (x : ℕ) (xs ys : List ℕ) (h : ∀ y ∈ ys.head?, x < y) :
    mergeD (x :: xs) ys = x :: mergeD xs ys := by
  cases ys with
  | nil => rw [mergeD_nil_right, mergeD_nil_right]
  | cons y ys => rw [mergeD_cons, if_pos (h y rfl)]

theorem mergeD_emitY (y : ℕ) (xs ys : List ℕ) (h : ∀ x ∈ xs.head?, y < x) :
    mergeD xs (y :: ys) = y :: mergeD xs ys := by
  cases xs with
  | nil => rw [mergeD_nil_left, mergeD_nil_left]
  | cons x xs =>
    have := h x rfl
    rw [mergeD_cons, if_neg (by omega), if_pos this]

theorem mergeD_emitEq (x : ℕ) (xs ys : List ℕ) : mergeD (x :: xs) (x :: ys) = x :: mergeD xs ys := by
  rw [mergeD_cons, if_neg (lt_irrefl x), if_neg (lt_irrefl x)]

theorem head?_drop (A : List ℕ) (i : ℕ) (h : i < A.length) : (A.drop i).head? = some A[i] := by
  rw [drop_cons_getElem A i h]; rfl

theorem drop_eq_nil' (A : List ℕ) (i : ℕ) (h : A.length ≤ i) : A.drop i = [] := List.drop_eq_nil_of_le h

/-- Only the listed registers changed (arrays may change). -/
def Frame' (R : List ℕ) (σ σ' : St) : Prop := ∀ x, x ∉ R → σ'.reg x = σ.reg x

section
variable (E : Env)

/-- The facts every pass needs. -/
structure MInv (aS aT L M c : ℕ) (A : List ℕ) (σ : St) : Prop where
  r0 : σ.reg 0 = 0
  r1 : σ.reg 1 = 1
  len : A.length = L
  arrA : ∀ t (h : t < L), σ.arr aS t = A[t]'(by rw [len]; exact h)
  sent : σ.arr aS L = M
  rC : σ.reg mC = c
  rL2 : σ.reg mL2 = 2 * L
  rS : σ.reg mS = σ.reg mI + σ.reg mJ
  iL : σ.reg mI ≤ L
  jL : σ.reg mJ ≤ L
  kij : σ.reg mK ≤ σ.reg mI + σ.reg mJ
  inv : outL aT (σ.reg mK) σ ++ mergeD (A.drop (σ.reg mI)) ((A.map (· + c)).drop (σ.reg mJ)) =
    mergeD A (A.map (· + c))

theorem MInv.next {aS aT L M c : ℕ} {A : List ℕ} {σ σ' : St} (h : MInv aS aT L M c A σ) (i' j' v : ℕ)
    (r0 : σ'.reg 0 = 0) (r1 : σ'.reg 1 = 1) (hS : σ'.arr aS = σ.arr aS) (rC : σ'.reg mC = c)
    (rL2 : σ'.reg mL2 = 2 * L) (rI : σ'.reg mI = i') (rJ : σ'.reg mJ = j') (rK : σ'.reg mK = σ.reg mK + 1)
    (rS : σ'.reg mS = i' + j') (hi : i' ≤ L) (hj : j' ≤ L) (hij : σ.reg mI + σ.reg mJ + 1 ≤ i' + j')
    (hout : outL aT (σ.reg mK + 1) σ' = outL aT (σ.reg mK) σ ++ [v])
    (hm : mergeD (A.drop (σ.reg mI)) ((A.map (· + c)).drop (σ.reg mJ)) =
      v :: mergeD (A.drop i') ((A.map (· + c)).drop j')) : MInv aS aT L M c A σ' where
  r0 := r0
  r1 := r1
  len := h.len
  arrA := fun t ht => by rw [hS]; exact h.arrA t ht
  sent := by rw [hS]; exact h.sent
  rC := rC
  rL2 := rL2
  rS := by rw [rS, rI, rJ]
  iL := by rw [rI]; exact hi
  jL := by rw [rJ]; exact hj
  kij := by have := h.kij; rw [rK, rI, rJ]; omega
  inv := by rw [rK, rI, rJ, hout, List.append_assoc, List.singleton_append, ← hm]; exact h.inv

theorem arr_val {aS aT L M c : ℕ} {A : List ℕ} {σ : St} (h : MInv aS aT L M c A σ) (i : ℕ) (hi : i ≤ L) :
    ∃ x, σ.arr aS i = x ∧ (∀ hi' : i < A.length, x = A[i]) ∧ (L ≤ i → x = M) := by
  refine ⟨_, rfl, fun hi' => h.arrA i (by rw [← h.len]; exact hi'), fun h' => ?_⟩
  rw [show i = L by omega]; exact h.sent

theorem merge_step (aS aT L M c : ℕ) (A : List ℕ) (hST : aS ≠ aT) (hAM : ∀ x ∈ A, x + c < M)
    (hMw : M + c < 2 ^ E.w) (hLw : 2 * L + 2 < 2 ^ E.w) (hAw : E.A * (2 * L + 2) ≤ 2 ^ (E.w - 1))
    (σ : St) (h : MInv aS aT L M c A σ) (hr : σ.reg mI + σ.reg mJ < 2 * L) :
    ∃ σ', Ok E (mergeBody aS aT) σ σ' 18 ∧ σ'.pos = σ.pos ∧ MInv aS aT L M c A σ' ∧
      σ.reg mI + σ.reg mJ + 1 ≤ σ'.reg mI + σ'.reg mJ ∧ (∀ a, a ≠ aT → σ'.arr a = σ.arr a) ∧
      Frame' [mI, mJ, mK, mX, mY, mS] σ σ' := by
  have hL := h.len
  have hiL := h.iL
  have hjL := h.jL
  have hk := h.kij
  obtain ⟨X, hXe, hXA, hXM⟩ := arr_val h (σ.reg mI) h.iL
  obtain ⟨Y0, hYe, hYA, hYM⟩ := arr_val h (σ.reg mJ) h.jL
  have hAget : ∀ t (ht : t < A.length), A[t] + c < M := fun t ht => hAM _ (List.getElem_mem ht)
  have hXle : X ≤ M := by
    by_cases hi : σ.reg mI < L
    · rw [hXA (by omega)]; have := hAget _ (show σ.reg mI < A.length by omega); omega
    · rw [hXM (by omega)]
  have hYle : Y0 ≤ M := by
    by_cases hj : σ.reg mJ < L
    · rw [hYA (by omega)]; have := hAget _ (show σ.reg mJ < A.length by omega); omega
    · rw [hYM (by omega)]
  set i := σ.reg mI with hi
  set j := σ.reg mJ with hj
  set k := σ.reg mK with hkk
  clear_value i j k
  set σ1 := σ.set mX X with hσ1
  set σ2 := σ1.set mY Y0 with hσ2
  set σ3 := σ2.set mY (Y0 + c) with hσ3
  have l1 : Ok E (.ld mX aS mI) σ σ1 3 :=
    Ok.congr (Ok.ld mX aS mI σ (le_trans (Nat.mul_le_mul_left _ (by omega)) hAw)) (by rw [← hi, hXe])
  have l2 : Ok E (.ld mY aS mJ) σ1 σ2 3 :=
    Ok.congr (Ok.ld mY aS mJ σ1 (le_trans (Nat.mul_le_mul_left _ (by simp [hσ1]; omega)) hAw))
      (by simp [hσ2, hσ1, ← hj, hYe])
  have l3 : Ok E (.op .add mY mY mC) σ2 σ3 1 :=
    Ok.op' E (by simp [hσ3, hσ2, hσ1, h.rC, opv_add (show Y0 + c < 2 ^ E.w by omega)])
  have r3X : σ3.reg mX = X := by simp [hσ3, hσ2, hσ1]
  have r3Y : σ3.reg mY = Y0 + c := by simp [hσ3]
  have g3 : ∀ y, y ≠ mX → y ≠ mY → σ3.reg y = σ.reg y := fun y a b => by simp [hσ3, hσ2, hσ1, a, b]
  have a3 : σ3.arr = σ.arr := by simp [hσ3, hσ2, hσ1]
  have a3' : ∀ a t, σ3.arr a t = σ.arr a t := fun a t => by rw [a3]
  have hstb : E.A * (σ3.reg mK + 1) ≤ 2 ^ (E.w - 1) :=
    le_trans (Nat.mul_le_mul_left _ (by rw [g3 mK (by decide) (by decide)]; omega)) hAw
  have hB : A.map (· + c) = A.map (· + c) := rfl
  have hBdrop : ∀ (hj' : j < L), (A.map (· + c)).drop j = (A[j]'(by omega) + c) :: (A.map (· + c)).drop (j + 1) := by
    intro hj'; rw [drop_cons_getElem _ j (by simp; omega)]; simp
  have hAdrop : ∀ (hi' : i < L), A.drop i = A[i]'(by omega) :: A.drop (i + 1) := fun hi' => drop_cons_getElem _ i (by omega)
  by_cases hxy : X < Y0 + c
  · -- emit X
    have hiL' : i < L := by
      by_contra hc
      have hX : X = M := hXM (by omega)
      have hY : Y0 = A[j]'(by omega) := hYA (by omega)
      have := hAget j (by omega); omega
    have hXv : X = A[i]'(by omega) := hXA (by omega)
    set σ6 := (((σ3.setA aT k X).set mI (i + 1)).set mK (k + 1)).set mS (i + 1 + j) with hσ6
    have hb : Ok E (mergeBody aS aT) σ σ6 18 := by
      unfold mergeBody
      refine Ok.mono (Ok.seq l1 (Ok.seq l2 (Ok.seq l3 (Ok.seq (Ok.iteT (by rw [r3X, r3Y]; exact hxy)
        (Ok.seq (Ok.congr (Ok.st aT mK mX σ3 hstb) (by rw [r3X, g3 mK (by decide) (by decide), ← hkk]))
          (Ok.op' E rfl)))
        (Ok.seq (Ok.op' E rfl) (Ok.op' E ?_)))))) (by omega)
      simp [hσ6, g3 mI (by decide) (by decide), g3 mK (by decide) (by decide), g3 mJ (by decide) (by decide),
        g3 1 (by decide) (by decide), h.r1, ← hi, ← hj, ← hkk,
        opv_add (show i + 1 < 2 ^ E.w by omega), opv_add (show k + 1 < 2 ^ E.w by omega),
        opv_add (show i + 1 + j < 2 ^ E.w by omega)]
    refine ⟨σ6, hb, by simp [hσ6, hσ3, hσ2, hσ1], ?_, by simp [hσ6, g3 mJ (by decide) (by decide), ← hj],
      fun a ha => by funext t; simp [hσ6, a3', ha], ?_⟩
    · refine h.next (i + 1) j X (by simp [hσ6, g3 0 (by decide) (by decide), h.r0])
        (by simp [hσ6, g3 1 (by decide) (by decide), h.r1]) (by funext t; simp [hσ6, a3', hST])
        (by simp [hσ6, g3 mC (by decide) (by decide), h.rC]) (by simp [hσ6, g3 mL2 (by decide) (by decide), h.rL2])
        (by simp [hσ6]) (by simp [hσ6, g3 mJ (by decide) (by decide), ← hj]) (by simp [hσ6, ← hkk]) (by simp [hσ6])
        (by omega) hjL (by omega) ?_ ?_
      · rw [← hkk, outL_congr aT (k + 1) (σ3.setA aT k X) σ6 (by simp [hσ6]), outL_setA,
          outL_congr aT k σ σ3 (by rw [a3])]
      · rw [← hi, ← hj, hAdrop hiL', hXv]
        refine mergeD_emitX _ _ _ fun y hy => ?_
        by_cases hj' : j < L
        · rw [hBdrop hj'] at hy; simp at hy; subst hy
          rw [← hXv, ← hYA (by omega)]; exact hxy
        · rw [drop_eq_nil' _ _ (by simp; omega)] at hy; simp at hy
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp [hσ6, hy.1, hy.2.2.1, hy.2.2.2.2.2]; exact g3 y hy.2.2.2.1 hy.2.2.2.2.1
  by_cases hyx : Y0 + c < X
  · -- emit Y
    have hjL' : j < L := by
      by_contra hc
      have := hYM (by omega); omega
    have hYv : Y0 = A[j]'(by omega) := hYA (by omega)
    set σ6 := (((σ3.setA aT k (Y0 + c)).set mJ (j + 1)).set mK (k + 1)).set mS (i + (j + 1)) with hσ6
    have hb : Ok E (mergeBody aS aT) σ σ6 18 := by
      unfold mergeBody
      refine Ok.mono (Ok.seq l1 (Ok.seq l2 (Ok.seq l3 (Ok.seq (Ok.iteF (by rw [r3X, r3Y]; exact hxy)
        (Ok.iteT (by rw [r3X, r3Y]; exact hyx)
        (Ok.seq (Ok.congr (Ok.st aT mK mY σ3 hstb) (by rw [r3Y, g3 mK (by decide) (by decide), ← hkk]))
          (Ok.op' E rfl))))
        (Ok.seq (Ok.op' E rfl) (Ok.op' E ?_)))))) (by omega)
      simp [hσ6, g3 mI (by decide) (by decide), g3 mK (by decide) (by decide), g3 mJ (by decide) (by decide),
        g3 1 (by decide) (by decide), h.r1, ← hi, ← hj, ← hkk,
        opv_add (show j + 1 < 2 ^ E.w by omega), opv_add (show k + 1 < 2 ^ E.w by omega),
        opv_add (show i + (j + 1) < 2 ^ E.w by omega)]
    refine ⟨σ6, hb, by simp [hσ6, hσ3, hσ2, hσ1], ?_, by simp [hσ6, g3 mI (by decide) (by decide), ← hi],
      fun a ha => by funext t; simp [hσ6, a3', ha], ?_⟩
    · refine h.next i (j + 1) (Y0 + c) (by simp [hσ6, g3 0 (by decide) (by decide), h.r0])
        (by simp [hσ6, g3 1 (by decide) (by decide), h.r1]) (by funext t; simp [hσ6, a3', hST])
        (by simp [hσ6, g3 mC (by decide) (by decide), h.rC]) (by simp [hσ6, g3 mL2 (by decide) (by decide), h.rL2])
        (by simp [hσ6, g3 mI (by decide) (by decide), ← hi]) (by simp [hσ6]) (by simp [hσ6, ← hkk]) (by simp [hσ6])
        hiL (by omega) (by omega) ?_ ?_
      · rw [← hkk, outL_congr aT (k + 1) (σ3.setA aT k (Y0 + c)) σ6 (by simp [hσ6]), outL_setA,
          outL_congr aT k σ σ3 (by rw [a3])]
      · rw [← hi, ← hj, hBdrop hjL', ← hYv]
        refine mergeD_emitY _ _ _ fun x hx => ?_
        by_cases hi' : i < L
        · rw [hAdrop hi'] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          rw [← hx, ← hXA (by omega)]; exact hyx
        · rw [drop_eq_nil' _ _ (by omega)] at hx; simp at hx
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp [hσ6, hy.2.1, hy.2.2.1, hy.2.2.2.2.2]; exact g3 y hy.2.2.2.1 hy.2.2.2.2.1
  · -- equal: emit once
    have hxe : X = Y0 + c := by omega
    have hiL' : i < L := by
      by_contra hc
      have hX := hXM (by omega)
      have hY : Y0 = A[j]'(by omega) := hYA (by omega)
      have := hAget j (by omega); omega
    have hjL' : j < L := by
      by_contra hc
      have hY := hYM (by omega)
      have hX : X = A[i]'(by omega) := hXA (by omega)
      have := hAget i (by omega); omega
    have hXv : X = A[i]'(by omega) := hXA (by omega)
    have hYv : Y0 = A[j]'(by omega) := hYA (by omega)
    set σ6 := ((((σ3.setA aT k X).set mI (i + 1)).set mJ (j + 1)).set mK (k + 1)).set mS (i + 1 + (j + 1))
      with hσ6
    have hb : Ok E (mergeBody aS aT) σ σ6 18 := by
      unfold mergeBody
      refine Ok.mono (Ok.seq l1 (Ok.seq l2 (Ok.seq l3 (Ok.seq (Ok.iteF (by rw [r3X, r3Y]; exact hxy)
        (Ok.iteF (by rw [r3X, r3Y]; exact hyx)
        (Ok.seq (Ok.congr (Ok.st aT mK mX σ3 hstb) (by rw [r3X, g3 mK (by decide) (by decide), ← hkk]))
          (Ok.seq (Ok.op' E rfl) (Ok.op' E rfl)))))
        (Ok.seq (Ok.op' E rfl) (Ok.op' E ?_)))))) (by omega)
      simp [hσ6, g3 mI (by decide) (by decide), g3 mK (by decide) (by decide), g3 mJ (by decide) (by decide),
        g3 1 (by decide) (by decide), h.r1, ← hi, ← hj, ← hkk,
        opv_add (show i + 1 < 2 ^ E.w by omega), opv_add (show j + 1 < 2 ^ E.w by omega),
        opv_add (show k + 1 < 2 ^ E.w by omega), opv_add (show i + 1 + (j + 1) < 2 ^ E.w by omega)]
    refine ⟨σ6, hb, by simp [hσ6, hσ3, hσ2, hσ1], ?_, ?_, fun a ha => by funext t; simp [hσ6, a3', ha], ?_⟩
    · refine h.next (i + 1) (j + 1) X (by simp [hσ6, g3 0 (by decide) (by decide), h.r0])
        (by simp [hσ6, g3 1 (by decide) (by decide), h.r1]) (by funext t; simp [hσ6, a3', hST])
        (by simp [hσ6, g3 mC (by decide) (by decide), h.rC]) (by simp [hσ6, g3 mL2 (by decide) (by decide), h.rL2])
        (by simp [hσ6]) (by simp [hσ6]) (by simp [hσ6, ← hkk]) (by simp [hσ6])
        (by omega) (by omega) (by omega) ?_ ?_
      · rw [← hkk, outL_congr aT (k + 1) (σ3.setA aT k X) σ6 (by simp [hσ6]), outL_setA,
          outL_congr aT k σ σ3 (by rw [a3])]
      · rw [← hi, ← hj, hAdrop hiL', hBdrop hjL', ← hXv, ← hYv, ← hxe]
        exact mergeD_emitEq _ _ _
    · simp [hσ6]; omega
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp [hσ6, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.2.2]; exact g3 y hy.2.2.2.1 hy.2.2.2.2.1

theorem MInv.done {aS aT L M c : ℕ} {A : List ℕ} {σ : St} (h : MInv aS aT L M c A σ)
    (hd : 2 * L ≤ σ.reg mI + σ.reg mJ) : outL aT (σ.reg mK) σ = mergeD A (A.map (· + c)) := by
  have h1 := h.iL; have h2 := h.jL
  have := h.inv
  rw [drop_eq_nil' _ _ (by rw [h.len]; omega), drop_eq_nil' _ _ (by simp [h.len]; omega), mergeD_nil_left,
    List.append_nil] at this
  exact this

theorem merge_loop (aS aT L M c : ℕ) (A : List ℕ) (hST : aS ≠ aT) (hAM : ∀ x ∈ A, x + c < M)
    (hMw : M + c < 2 ^ E.w) (hLw : 2 * L + 2 < 2 ^ E.w) (hAw : E.A * (2 * L + 2) ≤ 2 ^ (E.w - 1)) :
    ∀ (r : ℕ) (σ : St), MInv aS aT L M c A σ → 2 * L ≤ σ.reg mI + σ.reg mJ + r →
      ∃ σ', Ok E (.loop mS mL2 (mergeBody aS aT)) σ σ' (20 * r + 2) ∧ σ'.pos = σ.pos ∧
        outL aT (σ'.reg mK) σ' = mergeD A (A.map (· + c)) ∧ σ'.reg mK ≤ 2 * L ∧
        (∀ a, a ≠ aT → σ'.arr a = σ.arr a) ∧ Frame' [mI, mJ, mK, mX, mY, mS] σ σ'
  | r, σ, h, hr => by
    by_cases hd : 2 * L ≤ σ.reg mI + σ.reg mJ
    · exact ⟨σ, Ok.mono (Ok.loop_exit (by rw [h.rS, h.rL2]; omega)) (by omega), rfl, h.done hd,
        by have := h.kij; have := h.iL; have := h.jL; omega, fun _ _ => rfl, fun _ _ => rfl⟩
    · obtain ⟨σ1, hb, hp, h1, hs, ha, hf⟩ := merge_step E aS aT L M c A hST hAM hMw hLw hAw σ h (by omega)
      have hr' : r ≠ 0 := by omega
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨σ', h', hp', ho', hk', ha', hf'⟩ := merge_loop aS aT L M c A hST hAM hMw hLw hAw r' σ1 h1 (by omega)
      refine ⟨σ', Ok.mono (Ok.loop_step (by rw [h.rS, h.rL2]; omega) hb h') (by omega), by rw [hp', hp], ho', hk',
        fun a ha'' => by rw [ha' a ha'', ha a ha''], fun x hx => by rw [hf' x hx, hf x hx]⟩
  termination_by r => r

end

end SS.Fast.Impl
