module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Defs

/-! A typed refinement of two actual roots in the post-pop reader slice.
The Boolean roots belong to the queue slice; the LoadedInt references are
local to the refinement and are interpreted in one valuation. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3

open Silmaril.Logic.Smt GuardBinding.Semantics

structure Join where
  vcSlot : Nat
  vcRoot : Nat
  specified : Nat
  negatedSpecified : Nat
  unspecified : Nat
  bindingSlot : Nat
  bindingRoot : Nat
  lhs : Nat
  value : Int

def decodeForm (form : SE) : Option Join := do
  let .list [.atom "body-vc3-v1",
    .list [.atom "vc", i, r, .list [.atom "or", .list [.atom "specified", x],
      .list [.atom "and", .list [.atom "not", .list [.atom "specified", y]],
        .list [.atom "unspecified", z]]]],
    .list [.atom "binding", j, q, .list [.atom "eq", .list [.atom "loaded-int", l],
      .list [.atom "specified-int", .atom n]]]] := form | none
  return ⟨← nat i, ← nat r, ← nat x, ← nat y, ← nat z, ← nat j, ← nat q, ← nat l, ← n.toInt?⟩

def decode (input : String) : Option (Capture × Join) := do
  if input.utf8ByteSize > 64 * 1024 then none else
    let some [s, j] := readForms input.toUTF8.data.toList | none
    return (← PostPopVC.decodeForm s, ← decodeForm j)

/-- Checks only the observed body item and its shared recognizer operand. -/
def checkVC (c : Capture) (j : Join) : Bool :=
  PostPopVC.check c && j.vcSlot == 3 && c.body[j.vcSlot]? == some j.vcRoot &&
  decide (j.negatedSpecified = j.specified ∧ j.unspecified = j.specified)

/-- Additionally links the restored equality to that operand. This is a
provenance check, not a premise needed to make the body item true. -/
def check (c : Capture) (j : Join) : Bool :=
  j.bindingSlot == 169 && c.postPop[j.bindingSlot]? == some j.bindingRoot &&
  j.vcRoot != j.bindingRoot && decide (j.lhs = j.specified) && checkVC c j

/-- Specified and unspecified are the two disjoint constructors of `Loaded`.
The unspecified recognizer is the complement of the specified recognizer. -/
def positive (j : Join) (v : Nat → Loaded) : Bool :=
  (v j.specified).isSpecified || (!(v j.negatedSpecified).isSpecified && !(v j.unspecified).isSpecified)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3
