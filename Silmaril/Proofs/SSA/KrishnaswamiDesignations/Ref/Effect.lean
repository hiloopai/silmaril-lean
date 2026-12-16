module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Effect.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Effect.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Γ : Ctx S} {l : S.LTy}

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem AgreeReg.proof_discard {A : S.Ty} {P : Assn I♭ Γ} {K : LTyR I♭ Γ (.arr A)}
    {c : RTm I♭ Γ (.arr A) .reg} {ε : Fx} (hc : ValidReg .tot K c P ε) (hro : ε.ro)
    (r : RTm I♭ Γ l .reg) : AgreeReg (.slet (.lam r.wk) c) r P := fun γ h hh g w hj => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  have htot : ¬ I.M.Diverges (c.den γ) w := ((hc γ).1.2 h hh g w hj).1
  have hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (fun _ : I.ty A => r.den γ) :=
    fun π hπ _ => r.supports_den γ π hπ
  have e : (RTm.slet (.lam (r.wk (A := A))) c).den γ = Tree.bind (c.den γ) fun _ => r.den γ := by
    show Tree.bind (c.den γ) (fun a => (r.wk (A := A)).den ((γ, a) : I.env (A :: Γ))) = _
    congr 1
    funext a
    rw [RTm.den_wk]
  rw [e]
  exact ((hc γ).holds.2.1 hro h hh g w hj).out_discard hM hN (c.supports_den γ) hd htot

theorem AgreeReg.proof_duplicate {A : S.Ty} {P : Assn I♭ Γ} {K : LTyR I♭ Γ (.arr A)}
    {c : RTm I♭ Γ (.arr A) .reg} {ε : Fx} (hc : ValidReg .part K c P ε) (hro : ε.ro)
    (r : RTm I♭ (A :: A :: Γ) l .reg) :
    AgreeReg (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  fun γ h hh g w hj => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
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
  have hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun a => Tree.bind (c.den γ) (k a) := by
    have := funSupports_cont (RTm.slet (.lam r) (c.wk (A := A))) γ id fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext a
    show Tree.bind ((c.wk (A := A)).den ((γ, a) : I.env (A :: Γ))) _ = _
    rw [RTm.den_wk]
    rfl
  have hd' : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun a => k a a := by
    have := funSupports_cont (r.subst₁ (.var .z)) γ id fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext a
    show (r.subst₁ (.var .z)).den ((γ, a) : I.env (A :: Γ)) = _
    rw [RTm.den_subst₁, I.val_var]
    rfl
  rw [e₁, e₂]
  exact ((hc γ).holds.2.1 hro h hh g w hj).out_dup hM hN (c.supports_den γ)
    (fun a => funSupports_cont r ((γ, a) : I.env (A :: Γ)) id fun _ _ => rfl) hd hd'

theorem AgreeReg.proof_commuteRo {A B : S.Ty} {P : Assn I♭ Γ} {K₁ : LTyR I♭ Γ (.arr A)}
    {K₂ : LTyR I♭ Γ (.arr B)} {c₁ : RTm I♭ Γ (.arr A) .reg} {c₂ : RTm I♭ Γ (.arr B) .reg}
    {ε₁ ε₂ : Fx} (h₁ : ValidReg .part K₁ c₁ P ε₁) (hro₁ : ε₁.ro)
    (h₂ : ValidReg .part K₂ c₂ P ε₂) (hro₂ : ε₂.ro) (r : RTm I♭ (B :: A :: Γ) l .reg) :
    AgreeReg (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P := fun γ h hh g w hj => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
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
  have hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun a => Tree.bind (c₂.den γ) (k a) := by
    have := funSupports_cont (RTm.slet (.lam r) (c₂.wk (A := A))) γ id fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext a
    exact i₁ a
  have hd' : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      fun b => Tree.bind (c₁.den γ) fun a => k a b := by
    have := funSupports_cont (RTm.slet (.lam (r.ren Ren.swap)) (c₁.wk (A := B))) γ id
      fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext b
    exact i₂ b
  have hk' : ∀ b, FunSupports (↑(supp (𝔸 := 𝔸) ((γ, b) : I.env (B :: Γ))) : Set 𝔸)
      fun a => k a b := fun b => by
    have := funSupports_cont (r.ren Ren.swap) ((γ, b) : I.env (B :: Γ)) id fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext a
    exact RTm.den_swap r γ a b
  rw [e₁, e₂]
  exact Machine.RoOut.out_comm hM hN (c₁.supports_den γ) (c₂.supports_den γ)
    (fun a => funSupports_cont r ((γ, a) : I.env (A :: Γ)) id fun _ _ => rfl) hk' hd hd'
    ((h₁ γ).holds.2.1 hro₁ h hh g w hj) ((h₂ γ).holds.2.1 hro₂ h hh g w hj)

theorem AgreeReg.proof_det {L : LTyR I♭ Γ l} {P : Assn I♭ Γ} {r r' : RTm I♭ Γ l .reg} {ε ε' : Fx}
    (hr : ValidReg .part L r P ε) (hnb : ε.nb) (hr' : ValidReg .part L r' P ε') (hdet : ε'.det)
    (href : AgreeReg (RTm.choice r r') r' P) : AgreeReg r r' P := fun γ h hh g w hj => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  obtain ⟨hnf, hnb', -⟩ := (hr γ).holds.2.2.2 hnb h hh g w hj
  have hone := (hr' γ).holds.2.2.1 hdet h hh g w hj
  let u : I.ty .unit := PUnit.unit
  let b₀ : I.ty (.sum .unit .unit) := Sum.inl u
  let 𝓔 : Fam 𝔸 (I.ty (.sum .unit .unit)) W :=
    (Assn.emp : Assn I♭ (.sum .unit .unit :: Γ)).fam γ
  let d : I.ty (.sum .unit .unit) → I.T (I.lab l) := fun b =>
    (RTm.case (.var .z) (r.wk (A := .sum .unit .unit)).wk (r'.wk (A := .sum .unit .unit)).wk).den
      ((γ, b) : I.env (.sum .unit .unit :: Γ))
  have hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d := funSupports_cont _ γ id fun _ _ => rfl
  have hv : I.val (.var .z) ((γ, b₀) : I.env (.sum .unit .unit :: Γ)) = Sum.inl u := by
    rw [I.val_var]
    rfl
  have hdb : d b₀ = r.den γ := by
    show (RTm.case (.var .z) (r.wk (A := .sum .unit .unit)).wk
      (r'.wk (A := .sum .unit .unit)).wk).den ((γ, b₀) : I.env (.sum .unit .unit :: Γ)) = _
    rw [RTm.den_case_of_inl hv _ _, RTm.den_wk, RTm.den_wk]
  have hs0 : supp (𝔸 := 𝔸) ((b₀, SepAlg.emp) : I.ty (.sum .unit .unit) × W) = ∅ :=
    Finset.subset_empty.1 (supp_subset fun π _ => by
      show (π • b₀, π • (SepAlg.emp : W)) = _
      rw [NomSepAlg.smul_emp (𝔸 := 𝔸)]
      rfl)
  have hmem : Res.mk ∅ (b₀, w) ∈ inhaleSet 𝓔 w :=
    ⟨b₀, SepAlg.emp, w, rfl, join_emp w, by rw [hs0, Finset.empty_sdiff]; exact Finset.disjoint_empty_left _,
      by rw [hs0, Finset.empty_sdiff]⟩
  have hex : I.M.ExitsTo (I.inhale (.sum .unit .unit) 𝓔) w (Res.mk ∅ (b₀, w)) :=
    ⟨∅, b₀, w, (Machine.exits_op_iff
      (a := inhA (actSigOf S I.base) (.sum .unit .unit : S.Ty) 𝓔)).2
      ⟨inhaleSet 𝓔 w, rfl, hmem, Finset.empty_subset _, Finset.disjoint_empty_left _,
        Finset.disjoint_empty_left _⟩, rfl⟩
  have hag : I.M.out (Tree.bind (I.inhale (.sum .unit .unit) 𝓔) d) w = I.M.out (r'.den γ) w :=
    href γ h hh g w hj
  obtain ⟨hF, hrest⟩ := Machine.out_eq_iff.1 hag
  have hnfc : ¬ I.M.Faults (Tree.bind (I.inhale (.sum .unit .unit) 𝓔) d) w :=
    fun hf => hone.1 (hF.1 hf)
  obtain ⟨hX, hD⟩ := hrest hnfc
  refine Machine.out_eq_of_refines hnf hnb' hone (fun o ho => (hX o).1 ?_) fun hdv => hD.1 ?_
  · have := Machine.ExitsTo.bind hM hN hd hex (Finset.disjoint_empty_left _)
      (by rw [hdb]; exact ho)
    rwa [Res.nu_empty] at this
  · exact Machine.ExitsTo.diverges_bind hM hd hex (Finset.disjoint_empty_left _)
      (by rw [hdb]; exact hdv)

end

end Ref

end SSA.Designated
