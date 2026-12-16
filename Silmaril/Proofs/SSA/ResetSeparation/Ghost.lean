module

public import Silmaril.Proofs.SSA.ResetSeparation.Congruence

/-! Transfer finite prefix laws from Neel Krishnaswami's Ref/GhostLaws.
Availability against a full frame forces an empty-token option. -/

@[expose] public noncomputable section
namespace SSA.ResetSeparation.Proofs
open Ref Nom SepAlg Machine
variable {Γ : Ctx sig} {l : sig.LTy} {T : sig.Ty} {X Y : Type} [Nominal ℕ X] [Nominal ℕ Y]

theorem by_world {c d : I.T X} {P : Set Token}
    (h : ∀ a ∈ P, ∀ g w, Join a g w → ∀ i, aux.out c (.at w i) = aux.out d (.at w i)) :
    agrees c d P := by
  rintro g v ⟨a,w,i,hp,hj,rfl⟩ _ _ (⟨e,_⟩ | ⟨_,rfl⟩)
  · cases e
  exact h a hp g w hj i

theorem _root_.SSA.ResetSeparation.agrees.prefix {c d : I.T X} {f : X → I.T Y} {s t u : Finset ℕ} {P}
    (h : agrees c d P) (hc : Supports (↑s : Set ℕ) c) (hd : Supports (↑t : Set ℕ) d)
    (hf : FunSupports (↑u : Set ℕ) f) : agrees (c.bind f) (d.bind f) P :=
  fun g => Agree.prefix aux_equivariant aux_noInvent hc hd hf (h g)

theorem _root_.SSA.ResetSeparation.agrees.cancel {c : I.T X} {f : X → I.T Y} {s t u : Finset ℕ} {P x}
    (p : Plain c) (h : I.M.Agree c (.ret x) P)
    (hc : Supports (↑s : Set ℕ) c) (hd : Supports (↑t : Set ℕ) (Tree.ret x : I.T X))
    (hf : FunSupports (↑u : Set ℕ) f) : agrees (c.bind f) (f x) P := by
  have e : agrees c (.ret x) P := by
    apply by_world
    intro a ha g w hj i
    have eq := h a ha g w hj
    exact plain_agree p (Acts.ret _ _) (fun hh => I.M.not_faults_ret ((out_eq_iff'.mp eq).1.mp hh)) eq i
  simpa only [Tree.ret_bind] using e.prefix hc hd hf

theorem AR.observeLaw {P : Assn I (T :: Γ)} {R : Assn I Γ}
    (e : Tm sig .pure Γ T) (hfun : ∀ γ, (P.fam γ).Functional)
    (hR : R.Entails ((P.subst e).star .top)) (r : RTm I (T :: Γ) l .reg) :
    AR (.observe T P r) (r.subst₁ e) R := fun γ => by
  rw [RTm.den_subst₁]
  refine agrees.cancel (plain_observe T (P.fam γ)) ?_ (supports_observe P γ)
    (supports_ret_val e γ) (funSupports_cont r γ id fun _ _ => rfl)
  have h := AgreeReg.observeLaw equivariant noInvent w1 e hfun hR (RTm.exit (.var .z)) γ
  rw [RTm.den_subst₁] at h
  simp only [RTm.den,Model.val_var] at h
  change I.M.Agree ((I.observe T (P.fam γ)).bind Tree.ret) _ _ at h
  rwa [Tree.bind_ret] at h

theorem AR.exhaleWeaken {P P' : Assn I (T :: Γ)} {F : Assn I Γ}
    (e : Tm sig .pure Γ T) (hPP' : P.Entails P') (hdet : ∀ γ, (P'.fam γ).Determinate)
    (r : RTm I (T :: Γ) l .reg) : AR (.exhale T P' r) (.exhale T P r) ((P.subst e).star F) := fun γ => by
  have h := AgreeReg.exhaleWeaken (F := F) equivariant noInvent w1 e hPP' hdet (RTm.exit (.var .z)) γ
  simp only [RTm.den,Model.val_var] at h
  change I.M.Agree ((I.exhale T (P'.fam γ)).bind Tree.ret) ((I.exhale T (P.fam γ)).bind Tree.ret) _ at h
  rw [Tree.bind_ret,Tree.bind_ret] at h
  refine agrees.prefix ?_ (supports_exhale P' γ) (supports_exhale P γ)
    (funSupports_cont r γ id fun _ _ => rfl)
  apply by_world
  intro a ha g w hj i
  obtain ⟨p,f,hp,hf,j⟩ := ha
  have ht := (triple_exhale (M₀ := I.mach) w1 (hdet γ) (I.val e γ) (F.supports γ)).1
  exact plain_agree (plain_exhale ..) (plain_exhale ..) (ht _ ⟨p,f,hPP' _ hp,hf,j⟩ _ _ hj).1
    (h _ ⟨p,f,hp,hf,j⟩ _ _ hj) i

theorem AR.newDiscard (r : RTm I Γ l .reg) (P : Assn I Γ) : AR (.new r.wk) r P := fun γ => by
  let c : RTm I Γ L .reg := .new (RTm.exit .unit).wk
  have h := AgreeReg.newDiscard equivariant noInvent w1 (RTm.exit .unit) P γ
  have eq : (RTm.new r.wk).den γ = (c.den γ).bind fun _ => r.den γ := by
    change (I.new.bind fun x => (r.wk (A := .base I.loc)).den (γ,I.ofName x)) =
      (I.new.bind fun _ => Tree.ret (PUnit.unit : I.ty U)).bind _
    rw [Tree.bind_assoc]
    congr 1
    funext x
    rw [Tree.ret_bind,RTm.den_wk]
  rw [eq]
  exact agrees.cancel (c := c.den γ) (f := fun _ => r.den γ) (x := PUnit.unit)
    (Acts.bind plain_new fun _ => Acts.ret _ _) h (c.supports_den γ) (supports_ret_val .unit γ)
    (u := supp γ) (fun π hp _ => r.supports_den γ π hp)

theorem AR.newInhale (r : RTm I (.base I.loc :: Γ) l .reg) (P : Assn I Γ) :
    AR (.new r) (.inhale (.base I.loc) Assn.emp r) P := fun γ => by
  let F : Assn I (.base I.loc :: Γ) := .emp
  have h := AgreeReg.newInhale (I := I) equivariant noInvent w1 Function.surjective_id
    (RTm.exit (.var .z)) P γ
  simp only [RTm.den,Model.val_var] at h
  change I.M.Agree (I.new.bind Tree.ret) ((I.inhale (.base I.loc) (F.fam γ)).bind Tree.ret) _ at h
  rw [Tree.bind_ret,Tree.bind_ret] at h
  refine agrees.prefix (c := I.new) (s := supp γ) ?_ (fun π _ => I.smul_new π)
    (supports_inhale F γ) (funSupports_cont r γ I.ofName I.ofName_smul)
  apply by_world
  intro a ha g w hj i
  exact plain_agree (d := I.inhale (.base I.loc) (F.fam γ)) plain_new (Acts.op (free_empty (F := F.fam γ) ⟨I.ofName 0,rfl⟩))
    ((triple_new_fresh (I := I) equivariant P γ) a ha g w hj).1 (h a ha g w hj) i

theorem cancel_available {P : Assn I (T :: Γ)} (γ : I.env Γ)
    (hav : ∀ w, ∃ a p, p ∈ P.sat (γ,a) ∧ ∃ v, Join w p v)
    (prec : ∀ δ, ((P.wk (A := U)).fam δ).Determinate) (r : RTm I Γ l .reg) (F : Set Token) :
    agrees ((RTm.inhale T P (.exhale U P.wk r.wk.wk)).den γ) (r.den γ) F := by
  obtain ⟨x,p,hp,_,hj⟩ := hav .red
  have hp0 := (occupied (join_comm hj) Token.noConfusion).1
  let c : RTm I Γ L .reg := .inhale T P (.exhale U P.wk (RTm.exit .unit))
  have hc : Plain (c.den γ) := Acts.bind (Acts.op (free_empty ⟨x,hp0 ▸ hp⟩))
    fun _ => Acts.bind (plain_exhale ..) fun _ => Acts.ret _ _
  have eq : (RTm.inhale T P (.exhale U P.wk r.wk.wk)).den γ = (c.den γ).bind fun _ => r.den γ := by
    unfold c
    simp only [RTm.den,Tree.bind_assoc]
    congr 1
    funext a
    congr 1
    funext b
    rw [Tree.ret_bind,RTm.den_wk,RTm.den_wk]
  rw [eq]
  refine agrees.cancel (f := fun _ => r.den γ) (x := PUnit.unit) hc ?_ (c.supports_den γ)
    (supports_ret_val .unit γ) (u := supp γ) (fun π h _ => r.supports_den γ π h)
  exact fun _ _ _ w _ => (outIs_inhaleExhale equivariant noInvent w1 w2 prec γ w (hav w)).out_eq
    (outIs_ret _ _)

theorem AR.fresh_cancel {P : Assn I (T :: .base I.loc :: Γ)} {F : Assn I Γ}
    (hav : P.AvailNu) (prec : ∀ δ, ((P.wk (A := U)).fam δ).Determinate) (r : RTm I Γ l .reg) :
    AR (.new (.inhale T P (.exhale U P.wk r.wk.wk.wk))) r F := by
  have e : AR (.inhale T P (.exhale U P.wk r.wk.wk.wk)) r.wk (F.wk.and Assn.fresh) := by
    rintro ⟨γ,x⟩
    apply by_world
    intro a ha g w hj i
    have hs : Disjoint (supp (𝔸 := ℕ) (x : ℕ)) (supp γ) := ha.2
    rw [supp_name] at hs
    have v (z) := hav γ z x (Finset.disjoint_singleton_left.mp hs)
      (by rw [token_supp]; exact Finset.notMem_empty _)
    exact cancel_available (P := P) (γ,x) v prec (r.wk (A := .base I.loc)) Set.univ g _ ⟨a,w,i,trivial,hj,rfl⟩ _ _ (join_emp _)
  exact fun γ g => ((AR.new e) γ g).trans (AR.newDiscard r F γ g)

end SSA.ResetSeparation.Proofs
