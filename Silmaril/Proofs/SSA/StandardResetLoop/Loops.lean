module

public import Silmaril.Proofs.SSA.StandardResetLoop.Simulation
public import Silmaril.Proofs.SSA.StandardResetLoop.Congruence

/-! Loop congruence via the identity square, and well-founded uniqueness. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

open Machine
variable {Γ : Ctx sig} {k k' l : sig.LTy}

theorem AL.fix {K : LTyR I Γ k} {M : LTyR I Γ k'}
    {s s' : RTm I Γ l (.lab k)} {t t' : RTm I Γ (.prod k k') (.lab k')}
    (ht : TypLab (.prod K M) t M) (hss : AL s s' K) (htt : AL t t' M) :
    AL (.fix s t) (.fix s' t') M := fun γ e => by
  have eq : hat (Tree.ret : I.lab k' → I.T (I.lab k')) = (Tree.ret : I.lab k ⊕ I.lab k' → _) := by
    funext z
    cases z
    · rfl
    · exact Tree.ret_bind ..
  have F : Square (supp γ) (t.den γ) (t'.den γ) Tree.ret (K.post γ) (M.post γ) :=
    { cs := t.funSupports_den γ
      ds := t'.funSupports_den γ
      ms := fun π _ x => Tree.smul_ret π x
      js := M.supports_post γ
      qs := LTyR.post_prod K M γ ▸ (K.prod M).supports_post γ
      typed := fun x => by rw [←LTyR.post_prod]; exact ht γ x
      eqn := fun x => by rw [eq,Tree.bind_ret,Tree.ret_bind]; exact htt γ x
      no := fun x _ _ => not_ret x }
  have mid := F.close (fun _ _ h => F.infinite (fun x w _ => ⟨x,w,fun _ _ _ => may_ret⟩) h) e
  rw [Tree.ret_bind] at mid
  exact agree_bind ((FunSupports.dagger F.cs).apply e) (s.funSupports_den γ)
    (s'.funSupports_den γ) (K.supports_post γ)
    (Triple.dagger hE F.cs (K.supports_post γ) F.qs F.typed e) mid fun x => hss γ x

theorem AL.unique {O : sig.Ty} {K : LTyR I Γ k} {M : LTyR I (O :: Γ) k'}
    {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')} {u : RTm I Γ l (.lab k')}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm ℕ) m n, ρ m n → ρ (π • m) (π • n))
    (hwf : WellFounded ρ) (ht : TypLab (.prod K.wk (M.lower ρ hρ)) t.wk M)
    (hu : AL u (t.ssubst (.pair s u)) M.ex) : AL u (.fix s t) M.ex := fun γ e => by
  let v := RTm.fix s t
  have recEq (n : I.ty O) : ∀ x, Same (u.den γ x) (v.den γ x) (M.at (γ,n) x) := by
    induction n using hwf.induction with
    | h n ih =>
      intro x
      have k := hu γ x
      rw [LTyR.at_ex,RTm.den_ssubst] at k
      refine same_trans (k.mono (Q := M.at (γ,n) x) fun _ p => ⟨n,p⟩) ?_
      have unfoldV : v.den γ = (RTm.slet (.pair s v) t).den γ :=
        (RTm.den_fix_beta s t γ).trans (RTm.den_ssubst ..)
      rw [unfoldV]
      have h := ht (γ,n) x
      rw [RTm.den_wk] at h
      refine suffix h ((t.funSupports_den γ).apply x) ((K.wk.prod (M.lower ρ hρ)).supports_post (γ,n))
        ((RTm.pair s u).funSupports_den γ) ((RTm.pair s v).funSupports_den γ) ?_
      rintro (y|z)
      · exact same_refl _ _
      change Same (u.den γ z) (v.den γ z) ((M.lower ρ hρ).at (γ,n) z)
      rw [LTyR.at_lower]
      rintro a ⟨m,r,p⟩
      exact ih m r z a p
  rw [LTyR.at_ex]
  rintro a ⟨n,p⟩
  exact recEq n e a p

end SSA.StandardResetLoop.Proofs
