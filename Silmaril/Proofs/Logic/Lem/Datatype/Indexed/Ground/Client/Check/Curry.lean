module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Curry

/-! # Recover the whole function equation from all argument tuples -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Proofs
open Core

theorem function_back {D J} {m} (a : Fin m → Types D J) (b : Types D J)
    (s : Value D (Types.arrows a b).src) (t : Value J (Types.arrows a b).dst)
    (ok : ∀ ys, b.back (Types.uncurry (fun i => (a i).dst) b.dst t ys) =
      Types.uncurry (fun i => (a i).src) b.src s (fun i => (a i).back (ys i))) :
    (Types.arrows a b).back t = s := by
  induction m with
  | zero => exact ok fun i => i.elim0
  | succ m ih =>
    refine funext fun x => ih (fun i => a i.succ) (s x) (t ((a 0).back.symm x)) ?_
    intro ys
    have e := ok (consArg ((a 0).back.symm x) ys)
    change _ = Types.uncurry _ _ (s ((a 0).back ((a 0).back.symm x))) (fun i => (a i.succ).back (ys i)) at e
    rw [Equiv.apply_symm_apply] at e
    exact e

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Proofs
