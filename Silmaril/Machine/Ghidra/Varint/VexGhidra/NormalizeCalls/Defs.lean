module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Defs
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize.Defs

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.NormalizeCalls
open Calls

def raw (bs : List Block) := bs.map Block.raw

/-- Only a retained terminal carries its original continuation. -/
def round (bs : List Block) : List Block :=
  bs.map fun b =>
    let cut := Normalize.pivot (raw bs) b.raw
    if cut = b.raw.address then b else ⟨Normalize.shorten b.raw cut, none⟩

def rounds : Nat → List Block → List Block
  | 0, bs => bs
  | n+1, bs => rounds n (round bs)

def normalize (bs : List Block) : Option (List Block) :=
  (Normalize.normalize (raw bs)).map fun _ => rounds bs.length bs

def fetch (l : Codec.Layout) (bs : List Block) (pc : Nat) (s : Machine) :=
  (lookup (·.raw.address) bs pc).bind fun b => step l b s

/-- A split may add a jump that leaves the continuation stack intact. -/
def Compatible (l : Codec.Layout) (src dst : List Block) : Prop :=
  ∀ s : Machine, s.expected ≠ [] →
    fetch l dst s.guest.rip s = fetch l src s.guest.rip s ∨
    ∃ t, fetch l dst s.guest.rip s = .ok t ∧ t.expected = s.expected ∧
      fetch l dst t.guest.rip t = fetch l src s.guest.rip s

def Certified (l : Codec.Layout) : Nat → List Block → Prop
  | 0, _ => True
  | n+1, bs => Compatible l bs (round bs) ∧ Certified l n (round bs)

/-- Prefix and original for a retained terminal, with identical type environments. -/
def prefixBlock (pc : Nat) (xs : List Vex.Raw.Stmt) (tail : Block) : Block :=
  ⟨{ address := pc, types := tail.raw.types, statements := xs,
     next := .const 64 tail.raw.address }, none⟩

def joined (pc : Nat) (xs : List Vex.Raw.Stmt) (tail : Block) : Block :=
  { tail with raw := { tail.raw with address := pc, statements := xs ++ tail.raw.statements } }

/-- A prefix transformer independent of the terminal and remaining statements.
It synchronizes RIP and leaves no live temporary bindings. -/
def Ready (l : Codec.Layout) (tail : Block) (xs : List Vex.Raw.Stmt)
    (s t : Machine) : Prop :=
  t.expected = s.expected ∧ t.guest.rip = tail.raw.address ∧
  ∀ finish ys, body l tail.raw.types s.expected finish (xs ++ ys) (s.guest, [], s.memory) =
    body l tail.raw.types s.expected finish ys (t.guest, [], t.memory)
