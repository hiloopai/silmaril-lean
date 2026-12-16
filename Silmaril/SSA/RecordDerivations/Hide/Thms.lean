module

public import Silmaril.SSA.RecordDerivations.Hide.Defs
import Silmaril.Proofs.SSA.RecordDerivations.Descend

/-! # Hiding a data witness in Neel Krishnaswami's refined SSA -/

public section
namespace SSA.RecordDerivations
open Ref SSA.Std BaseStructure BasePreservation.Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {L : LTyR (model N) Γ l} {t u v : RTm (model N) Γ l (.lab k)}
    {Y : sig.Ty} {X : LTyR (model N) (Y :: Γ) l} {B : LTyR (model N) (Y :: Γ) k}

/-- A scoped derivation is an original derivation. -/
theorem Scoped.derive {i : Site.J N} (d : Scoped i) : Proven i :=
  Proofs.erase d

/-- Every outer loop inference is allowed, including simulation and uniqueness. -/
theorem Scoped.of_outer {i : Site.J N} (d : Outer NoCut i) : Scoped i :=
  Proofs.promote d

/-- Use transitivity in the original interface, with a middle term from the smaller context. -/
theorem Scoped.trans (d : Scoped (.eqLab X t.wk v.wk B)) (e : Scoped (.eqLab X v.wk u.wk B)) :
    Scoped (.eqLab X t.wk u.wk B) :=
  .cut ⟨v, rfl⟩ d e

/-- Hide the witness at every entry of the record. No inhabitation assumption is needed. -/
theorem ex (d : Scoped (.eqLab L.wk t.wk u.wk B)) : Proven (.eqLab L t u B.ex) :=
  Proofs.ex d

/-- Without outer label transitivity the premise needs no scope checks. -/
theorem ex_outer (d : Outer NoCut (.eqLab L.wk t.wk u.wk B)) :
    Proven (.eqLab L t u B.ex) :=
  ex (Scoped.of_outer d)

/-- Unrelated intermediate handlers may use the witness when every outer
label inference is a record operation, structural rule or equivalence rule. -/
theorem ex_record (d : Outer RecordRule (.eqLab L.wk t.wk u.wk B)) :
    Proven (.eqLab L t u B.ex) :=
  ex (.record d)

end SSA.RecordDerivations
