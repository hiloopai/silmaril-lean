module

public import Silmaril.Machine.Ghidra.Varint.CodecOracle.Image
public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Defs

/-! Oracle-relative execution at the short codec ABI. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.CodecOracle

open Codec (State Event)
open Short (Call)
open Monotonicity (Program)

def layout : Codec.Layout := ⟨16, 32, 72⟩

def linked (s : State) : Bool :=
  (List.range 8).all fun i => s.bytes[72+i]? == some (some (4096 / 256^i).toUInt8)

/-- Actual ordinary RAM contains the slot, not a separate synthetic stack. -/
def Backing (s : State) : Prop := s.base = 0 ∧ 80 ≤ s.bytes.size ∧ linked s

inductive Input : Call → State → Prop
  | put {x s} (short : x.toNat < 16384) : Input (.put x) s
  | one {s} (a : UInt8) (first : s.bytes[16]? = some (some a)) (lo : a.toNat < 128) :
      Input .get s
  | two {s} (a b : UInt8) (first : s.bytes[16]? = some (some a)) (hi : 128 ≤ a.toNat)
      (second : s.bytes[17]? = some (some b)) (lo : b.toNat < 128) : Input .get s

/-- Index the independently specialized finite input domains. The two
seven-bit fields of a get are independent, including a zero high digit. -/
def select (c : Call) (s : State) : Option (Nat × Path × Nat) :=
  match c with
  | .length _ => none
  | .put x =>
    if x.toNat < 128 then some (192, put1, x.toNat)
    else if x.toNat < 16384 then some (192, put2, x.toNat)
    else none
  | .get => do
    let a ← s.bytes[16]?.join
    if a.toNat < 128 then return (272, get1, a.toNat)
    let b ← s.bytes[17]?.join
    if b.toNat < 128 then return (272, get2, (a.toNat - 128) * 128 + b.toNat)
    else none

abbrev Byte := Access Nat

def scatter (k : Direction) (p n v : Nat) : List Byte :=
  (List.range n).map fun i => ⟨k, p+i, v / 256^i % 256⟩

def pop := scatter .read 72 8 4096

def little : List Byte → Nat
  | [] => 0
  | a :: rest => a.value + 256 * little rest

/-- Apply every actual write, including its initialization bit. -/
def write (s : State) (g : List Byte) : Array (Option UInt8) :=
  g.foldl (fun xs a => xs.setIfInBounds a.addr (some a.value.toUInt8)) s.bytes

/-- Project one instruction's complete group. Reject unknown footprints.
The equality test checks byte order, values, direction and contiguous addresses. -/
def transfer (s : State) (g : List Byte) : Option State :=
  match g with
  | [⟨.read, p, v⟩] =>
    if (p == 16 || p == 17) && v < 256 && s.bytes[p]? == some (some v.toUInt8) then
      some { s with events := s.events.push ⟨.load, .buffer, p, 1, v⟩ }
    else none
  | ⟨.write, p, _⟩ :: _ =>
    let n := g.length
    let v := little g
    let buffer := (p == 16 || p == 17) && n == 1
    if (buffer || (p == 32 && n == 8)) && p+n ≤ s.bytes.size &&
        g == scatter .write p n v then
      let tag := if buffer then Codec.Tag.buffer else .result
      some { s with bytes := write s g, events := s.events.push ⟨.store, tag, p, n, v⟩ }
    else none
  | _ => none

def advance : List (List Byte) → State → Option State
  | [], s => some s
  | g :: rest, s => (transfer s g).bind (advance rest)

/-- Match all fetches and control edges, then consume all ordinary accesses.
Only the final instruction may pop the link. Validate its reads in the final RAM. -/
def retire (code : List Nat) (entry : Nat) (p : Path) (lane : Nat) (s : State) :
    Option (UInt64 × State) := do
  guard (code == snapshotBytes && s.base == 0 && checks code entry p.rows)
  let t ← advance (groups p.rows.dropLast lane) s
  guard (groups (p.rows.drop (p.rows.length - 1)) lane == [pop] && linked t)
  return (p.count.toUInt64, t)

def invokeOn (code : List Nat) (c : Call) (s : State) : Option (UInt64 × State) := do
  let (pc, p, lane) ← select c s
  retire code pc p lane s

def invoke := invokeOn image

def oracle : Monotonicity.Machine Call := fun c s l h =>
  l = layout ∧ ∃ r, invoke c s = some r ∧ h = .ok r

/-- Require backing and arguments on every reached ordinary call. -/
def Scoped : Program Call → State → Prop
  | .skip, _ => True
  | .call c, s => Backing s ∧ Input c s
  | .choice p q, s => Scoped p s ∧ Scoped q s
  | .seq p q, s => Scoped p s ∧
      ∀ ns t, Monotonicity.spec p s layout (.ok (ns, t)) → Scoped q t

/-- Once the buffer holds a short input, arbitrary finite choices and
sequences of these requests stay in scope. -/
def ShortProgram : Program Call → Prop
  | .skip => True
  | .call (.length _) => False
  | .call (.put x) => x.toNat < 16384
  | .call .get => True
  | .choice p q | .seq p q => ShortProgram p ∧ ShortProgram q

def ready : Monotonicity.Domain := fun s l => l = layout ∧ Backing s ∧ Input .get s

/-- A fully initialized caller with the noncanonical pair 80 00 and a valid slot. -/
def witness : State :=
  { bytes := ((Array.replicate 80 (some 0)).setIfInBounds 16 (some 128)).setIfInBounds 73 (some 16) }

def pair (x : UInt64) : Program Call := .seq (.call (.put x)) (.call .get)

end Silmaril.Machine.Ghidra.Varint.CodecOracle
