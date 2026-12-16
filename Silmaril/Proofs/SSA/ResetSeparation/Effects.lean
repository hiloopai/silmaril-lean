module

public import Silmaril.Proofs.SSA.ResetSeparation.Congruence

/-! Adapted from Neel Krishnaswami's Ref/Effect to the lifted assertions.
See NOTICES/KrishnaswamiSSA. -/

@[expose] public noncomputable section
namespace SSA.ResetSeparation.Proofs
open Ref Nom SepAlg Machine
open scoped Pointwise
variable {Γ : Ctx sig} {k k' l : sig.LTy}

def VT (m : Mode) (K : LTyR I Γ l) (r : RTm I Γ l .reg) (P : Assn I Γ) (ε : Fx) :=
  ∀ γ, valid m ε (supp γ) (r.den γ) (P.sat γ) (K.post γ) K.fx

theorem AR.discard {A : sig.Ty} {P : Assn I Γ} {K : LTyR I Γ (.arr A)}
    {c : RTm I Γ (.arr A) .reg} {ε : Fx} (hc : VT .tot K c P ε) (hro : ε.ro)
    (r : RTm I Γ l .reg) : AR (.slet (.lam r.wk) c) r P := fun γ q h hh g w hj => by
  have hM := aux_equivariant
  have hN := aux_noInvent
  have htot : ¬ aux.Diverges (c.den γ) w := ((hc γ q).1.1.2 h hh g w hj).1
  have hd : FunSupports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) (fun _ : I.ty A => r.den γ) :=
    fun π hπ _ => r.supports_den γ π hπ
  have e : (RTm.slet (.lam (r.wk (A := A))) c).den γ = Tree.bind (c.den γ) fun _ => r.den γ := by
    show Tree.bind (c.den γ) (fun a => (r.wk (A := A)).den ((γ, a) : I.env (A :: Γ))) = _
    congr 1
    funext a
    rw [RTm.den_wk]
  rw [e]
  exact (((hc γ q).1.2 .ro hro).1 h hh g w hj).out_discard hM hN (c.supports_den γ) hd htot

theorem AR.duplicate {A : sig.Ty} {P : Assn I Γ} {K : LTyR I Γ (.arr A)}
    {c : RTm I Γ (.arr A) .reg} {ε : Fx} (hc : VT .part K c P ε) (hro : ε.ro)
    (r : RTm I (A :: A :: Γ) l .reg) :
    AR (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  fun γ q h hh g w hj => by
  have hM := aux_equivariant
  have hN := aux_noInvent
  let k : I.ty A → I.ty A → I.T (I.lab l) := fun a b => r.den (((γ, a), b) : I.env (A :: A :: Γ))
  have e₁ : (RTm.slet (.lam (.slet (.lam r) (c.wk (A := A)))) c).den γ =
      Tree.bind (c.den γ) fun a => Tree.bind (c.den γ) (k a) := by
    show Tree.bind (c.den γ) (fun a => Tree.bind ((c.wk (A := A)).den ((γ, a) : I.env (A :: Γ)))
      fun b => r.den (((γ, a), b) : I.env (A :: A :: Γ))) = _
    congr 1
    funext a
    rw [RTm.den_wk]
  have e₂ : (RTm.slet (.lam (r.subst₁ (.var .z))) c).den γ =
      Tree.bind (c.den γ) fun a => k a a := by
    show Tree.bind (c.den γ) (fun a => (r.subst₁ (.var .z)).den ((γ, a) : I.env (A :: Γ))) = _
    congr 1
    funext a
    rw [RTm.den_subst₁, I.val_var]
    rfl
  have hd : FunSupports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) fun a => Tree.bind (c.den γ) (k a) := by
    have := funSupports_cont (RTm.slet (.lam r) (c.wk (A := A))) γ id fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext a
    show Tree.bind ((c.wk (A := A)).den ((γ, a) : I.env (A :: Γ))) _ = _
    rw [RTm.den_wk]
    rfl
  have hd' : FunSupports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) fun a => k a a := by
    have := funSupports_cont (r.subst₁ (.var .z)) γ id fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext a
    show (r.subst₁ (.var .z)).den ((γ, a) : I.env (A :: Γ)) = _
    rw [RTm.den_subst₁, I.val_var]
    rfl
  rw [e₁, e₂]
  exact (((hc γ q).1.2 .ro hro).1 h hh g w hj).out_dup hM hN (c.supports_den γ)
    (fun a => funSupports_cont r ((γ, a) : I.env (A :: Γ)) id fun _ _ => rfl) hd hd'

theorem AR.commuteRo {A B : sig.Ty} {P : Assn I Γ} {K₁ : LTyR I Γ (.arr A)}
    {K₂ : LTyR I Γ (.arr B)} {c₁ : RTm I Γ (.arr A) .reg} {c₂ : RTm I Γ (.arr B) .reg}
    {ε₁ ε₂ : Fx} (h₁ : VT .part K₁ c₁ P ε₁) (hro₁ : ε₁.ro)
    (h₂ : VT .part K₂ c₂ P ε₂) (hro₂ : ε₂.ro) (r : RTm I (B :: A :: Γ) l .reg) :
    AR (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P := fun γ q h hh g w hj => by
  have hM := aux_equivariant
  have hN := aux_noInvent
  let k : I.ty A → I.ty B → I.T (I.lab l) := fun a b => r.den (((γ, a), b) : I.env (B :: A :: Γ))
  have i₁ : ∀ a, (RTm.slet (.lam r) (c₂.wk (A := A))).den ((γ, a) : I.env (A :: Γ)) =
      Tree.bind (c₂.den γ) (k a) := fun a => by
    show Tree.bind ((c₂.wk (A := A)).den ((γ, a) : I.env (A :: Γ))) _ = _
    rw [RTm.den_wk]
    rfl
  have i₂ : ∀ b, (RTm.slet (.lam (r.ren Ren.swap)) (c₁.wk (A := B))).den
      ((γ, b) : I.env (B :: Γ)) = Tree.bind (c₁.den γ) fun a => k a b := fun b => by
    show Tree.bind ((c₁.wk (A := B)).den ((γ, b) : I.env (B :: Γ)))
      (fun a => (r.ren Ren.swap).den (((γ, b), a) : I.env (A :: B :: Γ))) = _
    rw [RTm.den_wk]
    congr 1
    funext a
    exact RTm.den_swap r γ a b
  have e₁ : (RTm.slet (.lam (.slet (.lam r) (c₂.wk (A := A)))) c₁).den γ =
      Tree.bind (c₁.den γ) fun a => Tree.bind (c₂.den γ) (k a) := by
    show Tree.bind (c₁.den γ) (fun a =>
      (RTm.slet (.lam r) (c₂.wk (A := A))).den ((γ, a) : I.env (A :: Γ))) = _
    congr 1
    funext a
    exact i₁ a
  have e₂ : (RTm.slet (.lam (.slet (.lam (r.ren Ren.swap)) (c₁.wk (A := B)))) c₂).den γ =
      Tree.bind (c₂.den γ) fun b => Tree.bind (c₁.den γ) fun a => k a b := by
    show Tree.bind (c₂.den γ) (fun b =>
      (RTm.slet (.lam (r.ren Ren.swap)) (c₁.wk (A := B))).den ((γ, b) : I.env (B :: Γ))) = _
    congr 1
    funext b
    exact i₂ b
  have hd : FunSupports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) fun a => Tree.bind (c₂.den γ) (k a) := by
    have := funSupports_cont (RTm.slet (.lam r) (c₂.wk (A := A))) γ id fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext a
    exact i₁ a
  have hd' : FunSupports (↑(supp (𝔸 := ℕ) γ) : Set ℕ)
      fun b => Tree.bind (c₁.den γ) fun a => k a b := by
    have := funSupports_cont (RTm.slet (.lam (r.ren Ren.swap)) (c₁.wk (A := B))) γ id
      fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext b
    exact i₂ b
  have hk' : ∀ b, FunSupports (↑(supp (𝔸 := ℕ) ((γ, b) : I.env (B :: Γ))) : Set ℕ)
      fun a => k a b := fun b => by
    have := funSupports_cont (r.ren Ren.swap) ((γ, b) : I.env (B :: Γ)) id fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext a
    exact RTm.den_swap r γ a b
  rw [e₁, e₂]
  exact Machine.RoOut.out_comm hM hN (c₁.supports_den γ) (c₂.supports_den γ)
    (fun a => funSupports_cont r ((γ, a) : I.env (A :: Γ)) id fun _ _ => rfl) hk' hd hd'
    (((h₁ γ q).1.2 .ro hro₁).1 h hh g w hj) (((h₂ γ q).1.2 .ro hro₂).1 h hh g w hj)

theorem AR.det {L : LTyR I Γ l} {P : Assn I Γ} {r r' : RTm I Γ l .reg} {ε ε' : Fx}
    (hr : VT .part L r P ε) (hnb : ε.nb) (hr' : VT .part L r' P ε') (hdet : ε'.det)
    (href : AR (RTm.choice r r') r' P) : AR r r' P := fun γ q h hh g w hj => by
  have hM := aux_equivariant
  have hN := aux_noInvent
  obtain ⟨hnf, hnb', -⟩ := ((hr γ q).1.2 .nb hnb).1 h hh g w hj
  have hone := ((hr' γ q).1.2 .det hdet).1 h hh g w hj
  let u : I.ty .unit := PUnit.unit
  let b₀ : I.ty (.sum .unit .unit) := Sum.inl u
  let 𝓔 : Fam ℕ (I.ty (.sum .unit .unit)) Token :=
    (Assn.emp : Assn I (.sum .unit .unit :: Γ)).fam γ
  let d : I.ty (.sum .unit .unit) → I.T (I.lab l) := fun b =>
    (RTm.case (.var .z) (r.wk (A := .sum .unit .unit)).wk (r'.wk (A := .sum .unit .unit)).wk).den
      ((γ, b) : I.env (.sum .unit .unit :: Γ))
  have hd : FunSupports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) d := funSupports_cont _ γ id fun _ _ => rfl
  have hv : I.val (.var .z) ((γ, b₀) : I.env (.sum .unit .unit :: Γ)) = Sum.inl u := by
    rw [I.val_var]
    rfl
  have hdb : d b₀ = r.den γ := by
    show (RTm.case (.var .z) (r.wk (A := .sum .unit .unit)).wk
      (r'.wk (A := .sum .unit .unit)).wk).den ((γ, b₀) : I.env (.sum .unit .unit :: Γ)) = _
    rw [RTm.den_case_of_inl hv _ _, RTm.den_wk, RTm.den_wk]
  obtain ⟨a,v,i,ha,hj',rfl⟩ := hh
  rcases hj with ⟨e,_⟩ | ⟨rfl,rfl⟩
  · cases e
  let w := World.at v i
  have hh : w ∈ pre q (P.sat γ) := ⟨a,v,i,ha,hj',rfl⟩
  have hex : aux.ExitsTo (I.inhale Bit 𝓔) w (Res.mk ∅ (b₀, w)) := by
    refine lift_exitsTo (Acts.op (free_empty ⟨b₀,rfl⟩)) ?_
    have he : supp (𝔸 := ℕ) (b₀,Token.empty) = ∅ := by
      rw [supp_prod, Std.supp_choice, token_supp, Finset.empty_union]
    have hm : Res.mk ∅ (b₀,v) ∈ inhaleSet 𝓔 v :=
      ⟨b₀,Token.empty,v,rfl,join_emp v,by rw [he,Finset.empty_sdiff]; exact Finset.disjoint_empty_left _,
        by rw [he,Finset.empty_sdiff]⟩
    exact ⟨∅,b₀,v,(exits_op_iff (a := inh Bit 𝓔)).mpr
      ⟨_,rfl,hm,Finset.empty_subset _,Finset.disjoint_empty_left _,Finset.disjoint_empty_left _⟩,rfl⟩
  have hag : aux.out (Tree.bind (I.inhale (.sum .unit .unit) 𝓔) d) w = aux.out (r'.den γ) w :=
    href γ q w hh _ w (join_emp _)
  obtain ⟨hF, hrest⟩ := Machine.out_eq_iff.1 hag
  have hnfc : ¬ aux.Faults (Tree.bind (I.inhale (.sum .unit .unit) 𝓔) d) w :=
    fun hf => hone.1 (hF.1 hf)
  obtain ⟨hX, hD⟩ := hrest hnfc
  refine Machine.out_eq_of_refines hnf hnb' hone (fun o ho => (hX o).1 ?_) fun hdv => hD.1 ?_
  · have := Machine.ExitsTo.bind hM hN hd hex (Finset.disjoint_empty_left _)
      (by rw [hdb]; exact ho)
    rwa [Res.nu_empty] at this
  · exact Machine.ExitsTo.diverges_bind hM hd hex (Finset.disjoint_empty_left _)
      (by rw [hdb]; exact hdv)

end SSA.ResetSeparation.Proofs
