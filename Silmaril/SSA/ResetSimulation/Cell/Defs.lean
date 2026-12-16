module

public import Silmaril.SSA.ResetSimulation.Thms
public import Silmaril.SSA.ResourceLaws.Refill.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/-!
# Two of Neel Krishnaswami's §4.8 heap schemas

The port's `Std.specs` registers no equations. This signature adds only
free-exhale and havoc-free, with a continuation typed in the original signature.
See [the notice](../../../../NOTICES/KrishnaswamiSSA/README.md).
-/

@[expose] public section

namespace SSA.ResetSimulation.Cell

open Nom Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}

/-- The free result is unit and unused. P is the rest of the owned heap. -/
inductive Schema (L : LTyR (model N) Γ k) :
    RTm (model N) Γ k .reg → RTm (model N) Γ k .reg → Assn (model N) Γ → Prop
  | freeExhale (a : Tm sig .pure Γ (.base .loc)) {r P ε}
      (tail : Der (Std.specs N) (HeapTypicality.effects N) (.reg .part L r P ε)) :
      Schema L (.op SEOp.free a r.wk) (.exhale .unit (ptAny a).wk r.wk) (P.star (ptAny a))
  | havocFree (a : Tm sig .pure Γ (.base .loc)) {r P ε}
      (tail : Der (Std.specs N) (HeapTypicality.effects N) (.reg .part L r P ε)) :
      Schema L (RTm.havoc (ptAny a) (.op SEOp.free a r.wk)) (.op SEOp.free a r.wk) (P.star (ptAny a))

/-- Same actions, effects and freshness. Every registered equation is valid (`schema_valid`). -/
noncomputable def signature (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) :=
  { Std.specs N with ax := Schema }

end SSA.ResetSimulation.Cell
