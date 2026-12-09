module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple

def pack (fields : List Key) : Key :=
  .openTuple :: fields.flatten ++ [.closeTuple]

structure RawObservation where
  code : Key
  word : UInt32
  deriving DecidableEq, Repr

/-- Each reached node uses one level, including a scalar or empty tuple.
Tuple admission checks the live fields against the stored canonical code. -/
def observeAt (heap : Heap) : Nat → Value → (seed : Option TextHash.Seed := none) → Option RawObservation
  | 0, _, _ => none
  | _ + 1, .scalar value, _ =>
    some ⟨[.scalar (ScalarKey.ofValue value)], scalarHash value⟩
  | _ + 1, .string text, seed =>
    seed.map fun selected => ⟨[.string text], TextHash.hashText selected text⟩
  | depth + 1, .tuple address, seed => do
    let cell ← heap[address]?
    match cell.contents with
    | .tuple fields (some cached) => do
      let observed ← fields.mapM (fun field => observeAt heap depth field seed)
      if cached = pack (observed.map RawObservation.code) then
        some ⟨cached, tupleHash (observed.map RawObservation.word)⟩
      else
        none
    | _ => none
  | _, _, _ => none

/-- Use a snapshot budget that fits both the Go comparison limit and the
standalone hash traversal's heap-sized budget. -/
def budget (heap : Heap) : Nat :=
  min Comparison.defaultDepth (heap.size + 1)

def profileWith (heap : Heap) (seed : Option TextHash.Seed) : KeyProfile :=
  fun key => (observeAt heap (budget heap) key seed).map fun out =>
    ⟨out.code, storedHash out.word⟩

def profile (heap : Heap) : KeyProfile := profileWith heap none

/-- Earlier live tuple cells retain their fields and their cache. Freezing a
cell may change its flag. Other cells are irrelevant to these key reads. -/
structure StableReads (before after : Heap) : Prop where
  size : before.size ≤ after.size
  tuples : ∀ (address : Lists.Address) (fields : List Value) (cache : Option Key) (frozen : Bool),
    before[address]? = some ⟨.tuple fields cache, frozen⟩ →
    ∃ flag, after[address]? = some ⟨.tuple fields cache, flag⟩

end Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple
