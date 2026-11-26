import Submission.Fast.HL.TgStep

/-!
# Registers stay word-sized

`tg_den_lt`: a register holding a word (`< 2 ^ w`) still holds a word after any statement, when the
random words are words.
-/

namespace SS.Fast.Impl.HL

section
variable (E : Env)

theorem tg_repD_lt (f : St → R × ℕ) (c y : ℕ)
    (hf : ∀ σ σ', (f σ).1 = .ok σ' → σ.reg y < 2 ^ E.w → σ'.reg y < 2 ^ E.w) :
    ∀ r k σ σ', (repD f c r k σ).1 = .ok σ' → k + r < 2 ^ E.w → σ.reg y < 2 ^ E.w → σ'.reg y < 2 ^ E.w
  | 0, k, σ, σ', h, hk, hy => by
    simp only [repD, R.ok.injEq] at h; rw [← h]; simp only [St.set_reg]; split_ifs <;> omega
  | r + 1, k, σ, σ', h, hk, hy => by
    simp only [repD] at h
    split at h
    · rename_i σ1 c1 hfe
      refine tg_repD_lt f c y hf r (k + 1) σ1 σ' h (by omega) (hf _ _ (by rw [hfe]) ?_)
      simp only [St.set_reg]; split_ifs <;> omega
    · simp at h
    · simp at h

theorem tg_den_lt (hρw : ∀ p, E.ρ p < 2 ^ E.w) (y : ℕ) :
    ∀ (s : Cm) (σ σ' : St), (den E s σ).1 = .ok σ' → σ.reg y < 2 ^ E.w → σ'.reg y < 2 ^ E.w
  | .asg x e, σ, σ', h, hy => by
    simp only [den] at h; split_ifs at h
    · simp only [R.ok.injEq] at h; subst h; simp only [St.set_reg]; split_ifs
      · exact Nat.mod_lt _ (by positivity)
      · exact hy
  | .sto a i v, σ, σ', h, hy => by
    simp only [den] at h; split_ifs at h
    · simp only [R.ok.injEq] at h; subst h; exact hy
  | .rnd x, σ, σ', h, hy => by
    simp only [den, R.ok.injEq] at h; subst h; simp only [St.adv_reg, St.set_reg]; split_ifs
    · exact hρw _
    · exact hy
  | .seq s t, σ, σ', h, hy => by
    simp only [den] at h
    split at h
    · rename_i σ1 c1 hs
      exact tg_den_lt hρw y t σ1 σ' h (tg_den_lt hρw y s σ σ1 (by rw [hs]) hy)
    · rename_i r hr; exact (hr σ' (den E s σ).2 (Prod.ext h rfl)).elim
  | .ite a b s t, σ, σ', h, hy => by
    simp only [den] at h; split_ifs at h
    · exact tg_den_lt hρw y s σ σ' h hy
    · exact tg_den_lt hρw y t σ σ' h hy
  | .rep c n s, σ, σ', h, hy => by
    simp only [den] at h; split_ifs at h with hn
    · exact tg_repD_lt E (den E s) c y (fun σ σ' h' => tg_den_lt hρw y s σ σ' h') _ _ _ _ h (by omega) hy
  | .halt _, σ, σ', h, hy => by simp [den] at h
  | .skip, σ, σ', h, hy => by simp only [den, R.ok.injEq] at h; rw [← h]; exact hy

end

end SS.Fast.Impl.HL
