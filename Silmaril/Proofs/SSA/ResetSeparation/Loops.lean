module

public import Silmaril.Proofs.SSA.ResetSeparation.Congruence

/-! Congruence and well-founded uniqueness on lifted posts.
Adapted from Neel Krishnaswami's Ref/Equal and Ref/Beta. -/

@[expose] public noncomputable section
namespace SSA.ResetSeparation.Proofs
open Ref Nom SepAlg Machine
open scoped Pointwise
variable {Γ : Ctx sig} {k k' l : sig.LTy}

theorem AL.fix {K : LTyR I Γ k} {M : LTyR I Γ k'}
    {s s' : RTm I Γ l (.lab k)} {t t' : RTm I Γ (.prod k k') (.lab k')}
    (ht : TypLab (.prod K M) t M) (hss : AL s s' K) (htt : AL t t' M) :
    AL (.fix s t) (.fix s' t') M := fun γ e g => by
  have hQI := post_prod g K M γ ▸ support_post g (.prod K M) γ
  have hc (x) : aux.Triple (t.den γ x) {h | (x,h) ∈ post g (M.post γ)}
      (sumPost (post g (K.post γ)) (post g (M.post γ))) := by
    rw [← post_prod]
    exact triple (ht γ x) g
  exact Agree.bind aux_equivariant aux_noInvent ((FunSupports.dagger (t.funSupports_den γ)).apply e)
    ((FunSupports.dagger (t'.funSupports_den γ)).apply e) (s.funSupports_den γ)
    (s'.funSupports_den γ) (support_post g K γ)
    (Triple.dagger aux_equivariant (t.funSupports_den γ) (support_post g K γ) hQI hc e)
    (Agree.dagger aux_equivariant aux_noInvent (t.funSupports_den γ) (t'.funSupports_den γ)
      (support_post g K γ) hQI hc (fun x => htt γ x g) e) fun x => hss γ x g

theorem AL.unique {O : sig.Ty} {K : LTyR I Γ k}
    {M : LTyR I (O :: Γ) k'} {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')}
    {u : RTm I Γ l (.lab k')}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm ℕ) m n, ρ m n → ρ (π • m) (π • n))
    (hwf : WellFounded ρ) (ht : TypLab (.prod K.wk (M.lower ρ hρ)) t.wk M)
    (hu : AL u (t.ssubst (.pair s u)) M.ex) : AL u (.fix s t) M.ex := fun γ e g => by
  have low (n) : post g ((M.lower ρ hρ).post (γ,n)) =
      {p | ∃ m, ρ m n ∧ p ∈ post g (M.post (γ,m))} := by
    rw [LTyR.post_lower]
    ext ⟨x,v⟩
    exact ⟨fun ⟨a,w,i,⟨m,r,h⟩,hj,hv⟩ => ⟨m,r,a,w,i,h,hj,hv⟩,
      fun ⟨m,r,a,w,i,h,hj,hv⟩ => ⟨a,w,i,⟨m,r,h⟩,hj,hv⟩⟩
  have hc (x) (n) : aux.Triple (t.den γ x) {h | (x,h) ∈ post g (M.post (γ,n))}
      (sumPost (post g (K.post γ)) {p | ∃ m, ρ m n ∧ p ∈ post g (M.post (γ,m))}) := by
    have h := triple (ht (γ,n) x) g
    rwa [RTm.den_wk,post_prod,LTyR.post_wk,low] at h
  have hu' (x) (n) : aux.Agree (u.den γ x) (Tree.bind (t.den γ x) (Sum.elim (s.den γ) (u.den γ)))
      {h | (x,h) ∈ post g (M.post (γ,n))} := by
    have h := hu γ x
    rw [RTm.den_ssubst,LTyR.at_ex] at h
    have eq : (RTm.slet (.pair s u) t).den γ x =
        Tree.bind (t.den γ x) (Sum.elim (s.den γ) (u.den γ)) := by
      show Tree.bind (t.den γ x) _ = _
      congr 1
      funext z
      cases z <;> rfl
    rw [eq] at h
    exact h.mono (Q := M.at (γ,n) x) (fun _ hw => ⟨n,hw⟩) g
  rw [LTyR.at_ex]
  rintro v ⟨a,w,i,⟨n,hn⟩,hj,hv⟩
  exact Agree.dagger_unique aux_equivariant aux_noInvent (t.funSupports_den γ) (s.funSupports_den γ)
    (u.funSupports_den γ) hwf (I := fun n => post g (M.post (γ,n))) (sL := fun n => supp γ ∪ supp n)
    (support_post g K γ)
    (fun n => by rw [←low,←supp_cons]; exact support_post g (M.lower ρ hρ) (γ,n))
    hc hu' e n v ⟨a,w,i,hn,hj,hv⟩

end SSA.ResetSeparation.Proofs
