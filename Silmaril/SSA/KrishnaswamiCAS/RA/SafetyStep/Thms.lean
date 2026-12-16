module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyRel.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.SafeNames.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Step.Thms
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.SafetyStep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyStep.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# The clauses of the actions and of `observe`, for RA-safety (notes/concurrent/safety.md 4.4)

A step of the model, in a thread on the RA machine.  The specification of an action is a triple on
the SC machine.  The step alone, with nothing shared, is SC-safe from the erasure of its part
(`Triple.safe`, `Safe.safeD`), so it is RA-safe at a current view ((RA-C) from SC to RA,
`Over.rSafeD_of_safeD`, at a tree of actions of the model).  This is the one use of SC safety: it
is how a specification that is stated on the SC machine reaches the RA machine.  The frame, the
names at the exit and the tree after the step are by the laws of RA-safety (`RSafeD.frame_sem`,
`RSafeD.names`, `RSafeD.bind`), and nothing of the tree after the step is read in SC.

* `ra_stepK`: a step of the model followed by a family of trees.
* `raPart_opAt`: the clause of an action (`SafeRel.OpAt`), for a specification that is valid.
  `raPart_op`: of each action, for the specifications of the calculus.
* `raPart_observe`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] {R : RAV.Over I.Mt Mem} {T : ThrModelD16 I}
  {Γ : Ctx S} {l : S.LTy}

/-- A step of the model followed by a family of trees, on the RA machine.  The step has a triple
from `Pre` to `Qs` on the SC machine.  A state of `Qs` at `x`, beside a part of the frame, is in
the set `P'` at `x`, and the tree at a value is safe in the relation from each known holding of
`P'` at it. -/
theorem ra_stepK {Post : PostL T l} {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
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
    (hr : ∀ x : I.ty A, (raPart R T).ValidAt Post (supp ((γ, x) : I.env (A :: Γ))) (d x) (P' x))
    {h : W} (hh : h ∈ Pre) {f : LPart 𝔸 W T.Fml} (hf : f ∈ F.sat γ) {ρ : (raPart R T).Rs}
    (hjq : Join (stPartD16 T h) f ((raPart R T).er ρ)) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hK : (raPart R T).Kn D ρ) :
    (raPart R T).safe Post D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => d (j x)) ρ :=
  proof_ra_stepK γ j hj hc hA hT hQs hlink hds hr hh hf hjq hD hK

/-- The clause of an action, for a specification that is valid on the SC machine: the triple of
the action, and the frame beside it. -/
theorem raPart_opAt {f : S.EOp} (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr) :
    (raPart R T).OpAt sp fr :=
  proof_raPart_opAt sp hsp

/-- **The clause of the actions**, for specifications that are valid. -/
theorem raPart_op {Sg : SpecsD16 I} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    (raPart R T).Op Sg :=
  fun f => raPart_opAt (Sg.sp f) (hSg f)

/-! ### The ghost steps -/

/-- **The clause of `observe`**: the `e` of the part of `P` is learnt. -/
theorem raPart_observe : (raPart R T).Observe :=
  proof_raPart_observe

end Ref

end SSA
