module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Proofs

open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

public theorem lc {term : Term} (closed : Closed term) : (toCSLib term).LC :=
  (closed_iff_lc term).mp closed

public theorem scoped_of_closed {term : Term} (closed : Closed term) (depth : Nat) :
    WellScoped depth term :=
  (wellScoped_iff_lcAt depth term).mpr
    (lcAt_le _ 0 depth (Nat.zero_le depth) ((wellScoped_iff_lcAt 0 term).mp closed))

public theorem contract {body arg result : CSLibTerm} (fnLC : body.abs.LC) (argLC : arg.LC)
    (opened : body.open' arg = result) : FullBeta (body.abs.app arg) result :=
  opened ▸ Xi.base (.beta fnLC argLC)

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Proofs
