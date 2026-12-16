module

public import Silmaril.SSA.Krishnaswami9BA.Conc.StepTot.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Step.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ValidTot.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.StepTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/StepTot.lean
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

section

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- A step of the model followed by a family of trees, in the total mode.  The step is one node,
with a total triple from `Pre` to `Qs`.  A state of `Qs` at `x`, beside a part of the frame, is in
the set `P'` at `x`, and the tree at a value is safe from each part of `P'` at it. -/
theorem safe_stepT {Post : PostL T l} {A : S.Ty} {a : I.sig.Act} {d : I.ty A → T.Tr (I.lab l)}
    {P' : I.ty A → Set (LPart 𝔸 W T.Fml)} {F : CAssn T Γ} (γ : I.env Γ)
    (j : I.sig.R a → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Tree.op a : I.T (I.sig.R a)))
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach)
      (Tree.op a : I.T (I.sig.R a)))
    {Pre : Set W} {Qs : Set (I.sig.R a × W)} (hT : I.M.TripleTotal (Tree.op a) Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPart T h) f qf → qf ∈ P' (j x))
    (hds : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hr : ∀ x : I.ty A, ∀ q ∈ P' x, ∀ D : Finset 𝔸,
      supp ((γ, x) : I.env (A :: Γ)) ⊆ D → supp q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ),
      q.2.Allows m O → SafePT Post D (d x) q m O)
    {h : W} (hh : h ∈ Pre) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) {m : WithTop ℕ} {O : Finset ℕ} (ha : q.2.Allows m O) :
    SafePT Post D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (Tree.op a : I.T (I.sig.R a)))
        fun x => d (j x)) q m O :=
  proof_safe_stepT hE hW1 γ j hj hc hA hT hQs hlink hds hr hh hf hjq hD hqD ha

/-- The clause of an action in the total mode, for a specification that is valid. -/
theorem scTot_opAt (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I.toInterpretation f) {fr : Prop} (hsp : sp.Valid fr) : (scTot T).OpAt sp fr :=
  proof_scTot_opAt hE hW1 hI hL sp hsp

/-- **The clause of the actions** in the total mode, for specifications that are valid. -/
theorem scTot_op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    {Sg : Specs I.toInterpretation}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) : (scTot T).Op Sg :=
  fun f => scTot_opAt hE hW1 hI hL (Sg.sp f) (hSg f)

/-! ### The ghost steps -/

/-- **The clause of `observe`** in the total mode: the `e` of the part of `P` is learnt.  `P` is
functional. -/
theorem scTot_observe : (scTot T).Observe :=
  proof_scTot_observe hE hW1

end

end Ref

end SSA.Designated
