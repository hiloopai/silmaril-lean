module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Example.Defs

/-! # Proofs for a dispatched pair payload re-tested after a request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispExample.ExampleProofs

open LocallyNameless (Pure)
open PinExample (RbOp)

theorem unitFill_ret : {n : Nat} → {Δ : BoundCtx (Ty Unit) n} → (T : DispTree RbOp Δ) →
    T.RetOK (false : Bool) (unitFill T)
  | _, _, .leaf => ⟨Pure.unit, trivial⟩
  | _, _, .test _ _ _ _ l r => ⟨fun s => unitFill_ret (l s), fun s => unitFill_ret (r s)⟩
  | _, _, .req _ _ _ k => fun s => unitFill_ret (k s)
  | _, _, .ptest _ _ _ k => fun s => unitFill_ret (k s)

theorem keepNewest_ops : keepNewest.OpsOK (false : Bool) :=
  ⟨(fun h => by cases h), ⟨.var 0 () rfl, rfl⟩, fun _ => trivial⟩

theorem inner_ops : inner.OpsOK (false : Bool) :=
  ⟨rfl, ⟨.var 3 () rfl, rfl⟩, (fun (s : Shape PinExample.prodTy) => match s with
    | .pair (.atom ()) (.atom ()) => keepNewest_ops), fun _ => trivial⟩

theorem getStep_ops : getStep.OpsOK (false : Bool) :=
  ⟨(fun h => by cases h), ⟨.var 2 () rfl, rfl⟩, (fun (s : Shape (Ty.base () : Ty Unit)) => match s with
    | .atom () => inner_ops)⟩

theorem retestT_ops : retestT.OpsOK (false : Bool) :=
  ⟨rfl, ⟨.var 0 () rfl, rfl⟩, (fun (s : Shape PinExample.prodTy) => match s with
    | .pair (.atom ()) (.atom ()) => getStep_ops), fun _ => trivial⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispExample.ExampleProofs
