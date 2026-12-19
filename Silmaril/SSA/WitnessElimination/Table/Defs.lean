module

public import Silmaril.SSA.WitnessElimination.Combined.Defs
public import Silmaril.SSA.HandlerChains.Defs

/-! # Tests of the typed existential rule with region equations

Independent extension of Neel Krishnaswami's *ssa-v2*, base §4.11.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public noncomputable section
namespace SSA.WitnessElimination.Table
open Ref SSA.Std RecordBasis RecordSaturation BaseRuleRepair HandlerChains HeapTypicality
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}

/-- In a component at fixed environment and argument, require a
possible clash in the witness graph and a possible change of argument.
They need not occur on the same heap. -/
def core (P : Assn (model N) (A :: Y :: Γ)) (es : List (Tm sig .pure Γ Y)) :=
  (remaining P es).and ((WitnessViews.remainder P).and
    (spread (hidden P) (ambiguous (hidden P))))

/-- The original failed conclusion, with the prescribed endpoint
typings. The five contracts stay fixed. Only the region table varies. -/
def Failure (T : Specs (model N)) (Γ : Ctx sig) (Y : sig.Ty) : Prop :=
  ∃ (l k : sig.LTy) (L : LTyR (model N) Γ l) (t u : RTm (model N) Γ l (.lab k))
    (B : LTyR (model N) (Y :: Γ) k),
    TypedEquation (extended T) (effects N) L.wk t.wk u.wk B ∧
      RecordObstruction.Separation (extended T) (effects N) L t u B.ex

/-- One arrow, one unrestricted exit. The same minimal input
predicate with one witness orbit must survive every finite list. -/
def Test (T : Specs (model N)) (Γ : Ctx sig) (Y : sig.Ty) : Prop :=
  ∃ (C A : sig.Ty) (t u : RTm (model N) Γ (.arr C) (.lab (.arr A)))
    (P : Assn (model N) (A :: Y :: Γ)),
    let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
    Antichain (hidden P) ∧ OneOrbit P ∧
    TypedEquation (extended T) (effects N) L.wk t.wk u.wk (.arr A P .none) ∧
      ∀ es, ¬ Der (extended T) (effects N) (.eqLab L t u (.arr A (core P es) .none))

end SSA.WitnessElimination.Table
