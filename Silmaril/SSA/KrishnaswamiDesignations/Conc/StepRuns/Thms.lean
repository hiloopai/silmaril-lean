module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.StepRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.StepRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/StepRuns.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {l : S.LTy}

/-- **A step of the model followed by a family of trees, on runs.**  The step has a triple from
`Pre` to `Qs`.  A state of `Qs` at `x`, beside a part of the frame, is in the set `P'` at `x`, and the
tree at a value is valid on runs from each part of `P'` at it. -/
theorem valid_stepK (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hI : I.mach.NoInvent)
    (hL : ∀ a, I.mach.LocalAct a)
    {Post : PostL T l} {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
    {d : I.ty A → T.Tr (I.lab l)}
    {P' : I.ty A → Set (LPart 𝔸 W T.Fml)} {F : CAssn T Γ} (γ : I.env Γ) (j : X → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c)
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach) c)
    {Pre : Set W} {Qs : Set (X × W)} (hT : I.M.Triple c Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPart T h) f qf → qf ∈ P' (j x))
    (hds : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hr : ∀ x : I.ty A, ∀ q ∈ P' x, ∀ D : Finset 𝔸,
      supp ((γ, x) : I.env (A :: Γ)) ⊆ D → supp q.1 ⊆ D → ValidP Post D (d x) q)
    {h : W} (hh : h ∈ Pre) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    ValidP Post D (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => d (j x)) q :=
  proof_valid_stepK hE hW1 hI hL γ j hj hc hA hT hQs hlink hds hr hh hf hjq hD hqD

/-- **The clause of an action, for validity on runs**, for a specification that is valid: the proof
of `scPart_opAt` with `valid_stepK` for `safe_stepK`. -/
theorem scRuns_opAt (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hI : I.mach.NoInvent)
    (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I.toInterpretation f) {fr : Prop} (hsp : sp.Valid fr) : (scRuns T).OpAt sp fr :=
  proof_scRuns_opAt hE hW1 hI hL sp hsp

/-- The clause (op-x) at the lift of a specification about the state: it is the clause of an
action (`SafeRel.opXAt_lift_iff`, which uses no law and no machine). -/
theorem scRuns_opXAt_lift (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I.toInterpretation f) {fr : Prop} (hsp : sp.Valid fr) :
    (scRuns T).OpXAt (sp.lift T) fr :=
  ((scRuns T).opXAt_lift_iff sp fr).2 (scRuns_opAt hE hW1 hI hL sp hsp)

/-- **The clause of the actions, for validity on runs**, for specifications that are valid. -/
theorem scRuns_op (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hI : I.mach.NoInvent)
    (hL : ∀ a, I.mach.LocalAct a) {Sg : Specs I.toInterpretation}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) : (scRuns T).Op Sg :=
  fun f => scRuns_opAt hE hW1 hI hL (Sg.sp f) (hSg f)

/-- **The clause of `observe`, for validity on runs**: the proof of `scPart_observe` with `valid_stepK`
for `safe_stepK`.  An `observe` is a step of the model with the ghost steps, as an action is. -/
theorem scRuns_observe (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) : (scRuns T).Observe :=
  proof_scRuns_observe hE hW1 hI hL

end Ref

end SSA.Designated
