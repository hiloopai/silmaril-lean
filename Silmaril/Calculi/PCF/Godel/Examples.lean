module

import Silmaril.Calculi.PCF.Godel.Thms
meta import Silmaril.Calculi.PCF.Godel.Thms

namespace Silmaril.Calculi.PCF.Godel

open TypedLambda Cslib.LambdaCalculus.LocallyNameless.Stlc

private def identity : Closed false (Ty.nat ⤳ Ty.nat) := .lam Term.v0

private def branch : Closed false .nat :=
  .app identity (Term.ite (Term.isZero Term.zero) (Term.num 2) (Term.omega .nat))

example : (termNat false [] .nat).decode? ((termNat false [] .nat).encode branch) =
    some branch := (termNat false [] .nat).decode_encode branch

example : (termBytes false [] .nat).decode? ((termBytes false [] .nat).encode branch) =
    some branch := (termBytes false [] .nat).decode_encode branch

#guard tyNat.encode (.arrow Ty.nat Ty.bool) == 83
#guard (termNat false [] .nat).encode (Term.num 2) == 1109
#guard (termBytes false [] .nat).encode (Term.num 2) == [85, 4]
#guard ((termBytes false [] .nat).decode? [85, 4]).isSome
#guard ((termBytes false [] .nat).decode? [85, 4, 0]).isNone
#guard ((termBytes false [] .nat).decode? []).isNone
#guard ((termNat false [] .bool).decode? 1109).isNone

private def olderVariable : Term false [Ty.bool, Ty.nat] .nat := .var (.succ .zero)

#guard (termNat false [Ty.bool, Ty.nat] .nat).encode olderVariable == 17
#guard ((termNat false [Ty.bool, Ty.nat] .nat).decode? 17).isSome
#guard ((termNat false [Ty.bool] .nat).decode? 17).isNone

private def parallelOr : Closed true .bool := Term.por Term.tt (Term.omega .bool)

#guard ((termNat true [] .bool).decode? ((termNat true [] .bool).encode parallelOr)).isSome
#guard ((termNat false [] .bool).decode? ((termNat true [] .bool).encode parallelOr)).isNone

example : EncodedEval (termBytes false [] .nat)
    ((termBytes false [] .nat).encode (Term.pred (Term.num 2)))
    ((termBytes false [] .nat).encode (Term.num 1)) :=
  (encodedEval_iff _ _ _).mpr (.pred (Eval.num 2))

end Silmaril.Calculi.PCF.Godel
