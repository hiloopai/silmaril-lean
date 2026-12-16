module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Heap.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution.Defs

/-! # Lowering the optional array request at an isolated SC call boundary -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Calloc

open Alloc (Heap Ref Ptr)

variable {T L : Type} {m : Bulk.Mask}

/-- The implementation requires just the memset bit of the bulk vocabulary. -/
def fill (enabled : m.set = true) (r : Ref) (n : Nat) : (bulkAPI m).Cmd :=
  (⟨some r, none⟩, ⟨⟨r.address, .memset 0, n⟩, enabled⟩)

/-- An unpublished operation can stall or fault. Only a completed operation
returns a new heap to the caller. Do not turn a failed write into OOM. -/
inductive Result where
  | done (out : Alloc.Result Ptr)
  | blocked
  | fault (reason : Bulk.Outcome)

def zeroFill (enabled : m.set = true) (g : Guard T L) (t : T) (l : L) (n : Nat)
    (out : Alloc.Result Ptr) : Result :=
  match out.1 with
  | .ok (some r) =>
    let cmd := fill enabled r n
    match (port g cmd.1).loop t cmd.2.val (out.2, l) with
    | none => .blocked
    | some (.ok _, u) => .done (.ok (some r), u.1)
    | some (other, _) => .fault other
  | _ => .done out

/-- Exact multiplication precedes narrowing to the unsigned malloc64 operand.
The lock and permissions cannot change between allocation and initialization. -/
def lower (enabled : m.set = true) (p : Alloc.Policy) (g : Guard T L) (t : T)
    (s : Heap × L) (c : Alloc.Choice) (a : Alloc.ArraySize) : Result :=
  if !g.owns t s.2 then .blocked
  else if 2^64 ≤ Alloc.scaled a then .done (.error .overflow, s.1)
  else
    let out := Alloc.run p s.1 c (.malloc64 (BitVec.ofNat 64 (Alloc.scaled a)))
    if g.commit s.2 s.1.table out.2.table then zeroFill enabled g t s.2 (Alloc.scaled a) out
    else .blocked

/-- No pin may refer to a future generation. -/
def Past (g : Guard T L) (s : Heap × L) : Prop :=
  ∀ r ∈ g.pins s.2, r.generation < s.1.table.next

/-- The two visible calls when a checked allocation succeeds. No independent
step, publication or other client request is inserted between them. -/
def word (B : Interface.{0, 0}) (G : Type) (enabled : m.set = true)
    (t : T) (n : Nat) (r : Ref) :
    List (Institution.Letter
      (Extension.sum (Extension.sum (Extension.sum Alloc.memory Alloc.api) B) (bulkAPI m)) T
      (((Alloc.Record Alloc.memory T ⊕ Alloc.Event T) ⊕ G) ⊕ bulkEvent T)) :=
  let op := Alloc.Op.malloc64 (BitVec.ofNat 64 n)
  let cmd := fill enabled r n
  [.call t (.inl (.inl (.inr op))) (.ok (some r)) (.inl (.inl (.inr (t, ⟨op, .ok (some r)⟩)))),
   .call t (.inr cmd) (.ok r.address) (.inr (cmd.1, t, cmd.2.val, .ok r.address))]

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Calloc
