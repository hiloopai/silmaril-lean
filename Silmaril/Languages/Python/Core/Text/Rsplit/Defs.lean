module

public import Silmaril.Languages.Python.Core.Text.Partition.Defs

/-! # Bounded `str.rsplit` with an explicit exact separator -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Text.Rsplit

/-- Bounds are on code points and explicit signed counts, not UTF-8 bytes.
An empty separator is a checked runtime error, even when the count is zero. -/
structure Plan where
  receiver : Text
  separator : Text
  maxsplit : Int
  receiverBound : receiver.points.length ≤ 128
  separatorBound : separator.points.length ≤ 32
  limitBound : -128 ≤ maxsplit ∧ maxsplit ≤ 128

def check? (receiver separator : Text) (maxsplit : Int) : Option Plan :=
  if a : receiver.points.length ≤ 128 then
    if b : separator.points.length ≤ 32 then
      if c : -128 ≤ maxsplit ∧ maxsplit ≤ 128 then some ⟨receiver, separator, maxsplit, a, b, c⟩
      else none
    else none
  else none

/-- A nonempty separator consumes at least one point per split. The receiver
length therefore suffices for every accepted negative count. -/
def Plan.fuel (plan : Plan) : Nat :=
  if plan.maxsplit < 0 then plan.receiver.points.length else plan.maxsplit.toNat

/-- Search the remaining prefix, prepending each selected right-hand piece to
its already ordered suffix. The unsplit prefix is always retained, even empty. -/
def collect (separator : Text) : Nat → Text → List Text → List Text
  | 0, source, suffix => source :: suffix
  | fuel + 1, source, suffix =>
    match source.partition? separator true with
    | some (left, middle, right) =>
      if middle.points.isEmpty then source :: suffix
      else collect separator fuel left (right :: suffix)
    | none => source :: suffix

def Plan.pieces (plan : Plan) : Option (List Text) :=
  if plan.separator.points.isEmpty then none
  else some (collect plan.separator plan.fuel plan.receiver [])

/-- Reinsert the original separator without changing point order. -/
def restore (separator : Text) (head : List UInt32) : List Text → List UInt32
  | [] => head
  | next :: rest => head ++ separator.points ++ restore separator next.points rest

end Silmaril.Languages.Python.Core.Text.Rsplit
