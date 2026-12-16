module

public import Silmaril.SSA.RecordSaturation.Defs
public import Silmaril.SSA.TypedCompleteness.Defs
public import Silmaril.SSA.RecordObstruction.Defs

/-! # Testing the original record rules in the standard heap calculus -/

@[expose] public section

namespace SSA.RecordSaturation

open Ref SSA.Std HeapTypicality BaseRuleRepair RecordObstruction
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}

/-- The caller is unchanged inside the stoup let. Encode the exit and
payload with the pinned dispatch syntax, as in typed C2 for regions. -/
noncomputable def single (t : RTm (model N) Γ l (.lab k)) : RTm (model N) Γ (.arr l.erase) (.lab k) :=
  .slet (realize (model N) (LTm.unpack l .stoup)) t

variable (N Γ)

/-- A counterexample to the original existential rule in this context,
with this witness sort. Both endpoint pairs are included. -/
def ExFailure (Y : sig.Ty) : Prop :=
  ∃ (l k : sig.LTy) (L : LTyR (model N) Γ l) (t u : RTm (model N) Γ l (.lab k))
    (B : LTyR (model N) (Y :: Γ) k),
    TypedEquation (specs N) (effects N) L.wk t.wk u.wk B ∧
    Separation (specs N) (effects N) L t u B.ex

/-- A counterexample to the original meet rule, with both partial
typings at each of the three records. -/
def MeetFailure : Prop :=
  ∃ (l k : sig.LTy) (L : LTyR (model N) Γ l) (t u : RTm (model N) Γ l (.lab k))
    (M U : LTyR (model N) Γ k),
    TypedEquation (specs N) (effects N) L t u M ∧
    TypedEquation (specs N) (effects N) L t u U ∧
    Separation (specs N) (effects N) L t u (M.meet U)

/-- One entry and one unrestricted exit. Each witness fiber is closed
under framing. The only syntactic tests are two original equations. -/
def SingleFailure (Y : sig.Ty) : Prop :=
  ∃ (C A : sig.Ty) (t u : RTm (model N) Γ (.arr C) (.lab (.arr A)))
    (P : Assn (model N) (A :: Y :: Γ)),
    let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
    let B := LTyR.arr (I := model N) A P .none
    Upward B ∧ Der (specs N) (effects N) (.eqLab L.wk t.wk u.wk B) ∧
    ¬ Der (specs N) (effects N) (.eqLab L t u B.ex)

end SSA.RecordSaturation
