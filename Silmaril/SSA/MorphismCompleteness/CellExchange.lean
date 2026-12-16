module

public import Silmaril.SSA.MorphismCompleteness.CellRules
public import Silmaril.SSA.RuleCorrespondence.Heap

import Silmaril.Proofs.SSA.MorphismCompleteness.CellExchange

/-!
# Separate actions and the standard specialization

New proofs over Neel Krishnaswami's sequential and nominal APIs.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules

open _root_.SSA Nom SepAlg Ref Std HeapTypicality Machine LocalOutcomes
open scoped Pointwise

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {G : Specs I} {Γ : Ctx S} {k : S.LTy} {P : Assn I Γ}

/-- (I3) from (I2) and (I9) for any two separately specified primitives,
even with a faulting continuation. No independence flag is needed. -/
theorem commute (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 N W) (hv : ∀ f, (G.sp f).Valid (G.fresh f)) (h9 : I9 G)
    (f g : S.EOp) (v : Tm S .pure Γ (S.esrc f)) (u : Tm S .pure Γ (S.esrc g))
    (e : Tm S .pure Γ (G.sp f).G) (e' : Tm S .pure Γ (G.sp g).G)
    (r : RTm I (S.etrg g :: S.etrg f :: Γ) k .reg)
    (hp : P.Entails ((((G.sp f).preAt v e).star ((G.sp g).preAt u e')).star .top)) :
    AgreeReg (.op f v (.op g u.wk r)) (.op g u (.op f v.wk (r.ren Ren.swap))) P :=
  Proofs.commute he hi hw hv h9 f g v u e e' r hp

variable {Δ : Ctx sig} {z : sig.LTy} {R : Assn (standard N).model Δ} {r s : RTm (standard N).model Δ z .reg}

/-- The schemas are exactly the previously validated ones at the standard interpretation. -/
theorem standard_iff :
    Rule (standard N) (Allocation.standardCells N) (specs N) R r s ↔
      RuleCorrespondence.HeapRule R r s :=
  Proofs.standard_iff

end Silmaril.SSA.MorphismCompleteness.CellRules
