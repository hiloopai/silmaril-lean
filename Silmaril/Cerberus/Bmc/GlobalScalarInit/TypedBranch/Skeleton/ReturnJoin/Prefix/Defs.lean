module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Semantics.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Prefix

open GuardBinding.Semantics.Decision (wireName minName maxName)

structure Arithmetic where
  signedWidth : Int
  unsignedWidth : Int
  signedRemainder : Int
  unsignedRemainder : Int
  deriving DecidableEq

/-- These are chosen values, not values forced by the in-range SMT branch. -/
def arithmetic (v : Valuation) (z : Int) : Arithmetic :=
  let width := 1 + v.rf.guard.int (wireName maxName) - v.rf.guard.int (wireName minName)
  ⟨width,width,z % width,z % width⟩

/-- Supply only the seven converter-local symbols. Read primitives, target
bounds, pointers, guards, selectors, clocks and relations are inherited. -/
def extend (v : Valuation) (z : Int) (a : Arithmetic) : Valuation :=
  let g := v.rf.guard
  let ints := [(nName,z), (dName true,a.signedWidth), (dName false,a.unsignedWidth),
    (rName true,a.signedRemainder), (rName false,a.unsignedRemainder)]
  let guard := {g with
    int := fun k => ((ints.map fun (n,x) => (wireName n,x)).lookup k).getD (g.int k)
    loaded := fun k => if k == wireName inputName || k == wireName retName then .specified z else g.loaded k}
  {v with rf := {v.rf with write := {v.rf.write with pnvi := {v.rf.pnvi with guard := guard}}}}

/-- The structural part of the return join, without extracted values or ground
constant observations. Slot positions are absolute pre-block ordinals. -/
def linked (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration) (g : Projected.Execution) : Bool :=
  s.ast.functionKey == 484 && s.iteration == 0 && agreesInput s e it g &&
  s.slots.all fun q => q.absolute == (match q.role with
    | "bind-let" => 93 + q.localIndex
    | "return" => 174 + q.localIndex
    | _ => q.localIndex)

/-- Replay all twelve installed roots in one extension. Checking the arithmetic
choice separately makes the otherwise unconstrained in-range intermediates canonical. -/
def check (v : Valuation) (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration)
    (g : Projected.Execution) (z : Int) (a : Arithmetic) : Bool :=
  exact s && linked s e it g && (core s).isSome && decide (a = arithmetic v z) &&
  decide (v.rf.guard.int (wireName minName) ≤ z) && decide (z ≤ v.rf.guard.int (wireName maxName)) &&
  satisfied (extend v z a) s

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Prefix
