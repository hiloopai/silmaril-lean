module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Step.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Valid.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.SafetyNode.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Step

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Step.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

section

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- A step of the model followed by a family of trees.  The step has a triple from `Pre` to `Qs`.
A state of `Qs` at `x`, beside a part of the frame, is in the set `P'` at `x`, and the tree at a
value is safe from each part of `P'` at it. -/
theorem safe_stepK {Post : PostL T l} {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
    {d : I.ty A → T.Tr (I.lab l)}
    {P' : I.ty A → Set (LPart 𝔸 W T.Fml)} {F : CAssnD16 T Γ} (γ : I.env Γ) (j : X → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c)
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach) c)
    {Pre : Set W} {Qs : Set (X × W)} (hT : I.M.Triple c Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPartD16 T h) f qf → qf ∈ P' (j x))
    (hds : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hr : ∀ x : I.ty A, ∀ q ∈ P' x, ∀ D : Finset 𝔸,
      supp ((γ, x) : I.env (A :: Γ)) ⊆ D → supp q.1 ⊆ D → SafeP Post D (d x) q)
    {h : W} (hh : h ∈ Pre) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPartD16 T h) f q) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    SafeP Post D (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => d (j x)) q :=
  proof_safe_stepK hE hW1 γ j hj hc hA hT hQs hlink hds hr hh hf hjq hD hqD

/-- The clause of an action, for a specification that is valid: the triple of the action, and the
frame beside it.  The tree after the action learns that the result is new, if the specification
says so. -/
theorem scPart_opAt (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr) : (scPart T).OpAt sp fr :=
  proof_scPart_opAt hE hW1 hI hL sp hsp

/-- **The clause of the actions**, for specifications that are valid. -/
theorem scPart_op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {Sg : SpecsD16 I}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) : (scPart T).Op Sg :=
  fun f => scPart_opAt hE hW1 hI hL (Sg.sp f) (hSg f)

/-! ### The ghost steps -/

/-- **The clause of `observe`**: the `e` of the part of `P` is learnt.  `P` is functional.  The
variable that `observe` binds is a ghost variable, so the family after it need not be the meaning
of a region that has it. -/
theorem scPart_observe : (scPart T).Observe :=
  proof_scPart_observe hE hW1

end

end Ref

end SSA
