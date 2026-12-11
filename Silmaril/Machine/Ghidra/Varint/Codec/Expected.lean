module

public import Silmaril.Machine.Ghidra.Varint.Codec.Memory

/-! Independent wire and trace expectations for the SQLite fixture.
The first eight positions contribute seven bits each. A ninth byte
contributes all eight bits. The trace also depends on the entry point. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Codec.Expected

/-- Higher base-128 digits, each marked for continuation. -/
def leading : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => if n = 0 then [] else
      leading k (n / 128) ++ [(128 + n % 128).toUInt8]

/-- Shortest wire representation. All eight continuation positions are
required in the nine-byte form, even when the highest digit is zero. -/
def encode (x : UInt64) : List UInt8 :=
  let n := x.toNat
  if n < 2^56 then leading 7 (n / 128) ++ [(n % 128).toUInt8]
  else
    (List.range 8).map (fun i => (128 + n / (256 * 128^(7 - i)) % 128).toUInt8) ++
      [(n % 256).toUInt8]

/-- Consume at most eight seven-bit digits followed by one full octet.
The reader is called once per consumed position. -/
def scan {m : Type → Type} [Monad m] (next : Nat → m UInt8) :
    Nat → Nat → Nat → m (UInt64 × Nat)
  | 0, i, acc => do
    let b ← next i
    return ((acc * 256 + b.toNat).toUInt64, i + 1)
  | k + 1, i, acc => do
    let b ← next i
    let value := acc * 128 + b.toNat % 128
    if b.toNat < 128 then return (value.toUInt64, i + 1)
    scan next k (i + 1) value

/-- Accept overlong encodings and leave trailing input unread. -/
def decode (bytes : List UInt8) : Option (UInt64 × Nat) :=
  scan (fun i => bytes[i]?) 8 0 0

/-- Predict every put access directly from the wire digits. The scratch
read-modify-write is followed by three loads for the flag computations. -/
def putEvents (helper : Bool) (l : Layout) (x : UInt64) : List Event :=
  let wire := encode x
  let n := wire.length
  let buf (i value : Nat) := Event.mk .store .buffer (l.buffer + i) 1 value
  if n = 9 || (!helper && n ≤ 2) then
    wire.zipIdx.reverse.map fun (b, i) => buf i b.toNat
  else
    let wr (i value : Nat) := Event.mk .store .scratch (l.scratch + i) 1 value
    let rd (i value : Nat) := Event.mk .load .scratch (l.scratch + i) 1 value
    let low := x.toNat % 128
    let save := wire.reverse.zipIdx.map fun (b, i) => wr i (128 + b.toNat % 128)
    let clear := [rd 0 (128 + low), wr 0 low] ++ List.replicate 3 (rd 0 low)
    let copy := wire.zipIdx.flatMap fun (b, i) => [rd (n - 1 - i) b.toNat, buf i b.toNat]
    save ++ clear ++ copy

/-- Apply a predicted effect. Put loads always refer to earlier stores.
Each store replaces exactly its addressed interval, including the
initialization bits, and preserves everything else. -/
def effect (s : State) (e : Event) : Except Fault State := do
  let start := e.addr - s.base
  if e.addr < s.base || start + e.size > s.bytes.size then
    throw (.bounds e.kind e.addr e.size)
  let bytes := match e.kind with
    | .load => s.bytes
    | .store => s.bytes.mapIdx fun i old =>
      if start ≤ i && i < start + e.size then some (e.value >>> (8 * (i - start))).toUInt8
      else old
  return { s with bytes, events := s.events.push e }

def put (helper : Bool) (l : Layout) (x : UInt64) (s : State) :
    Except Fault (UInt64 × State) := do
  unless l.valid do throw .badLayout
  let final ← (putEvents helper l x).foldlM effect s
  return ((encode x).length.toUInt64, final)

/-- Look up a caller byte, distinguishing an unmapped address from an
uninitialized byte within the mapping. -/
def fetch (addr : Nat) : StateT State (Except Fault) UInt8 := fun s => do
  if addr < s.base then throw (.bounds .load addr 1)
  let some cell := s.bytes[addr - s.base]? | throw (.bounds .load addr 1)
  let some b := cell | throw (.uninitialized addr)
  return (b, { s with events := s.events.push ⟨.load, .buffer, addr, 1, b.toNat⟩ })

def get (l : Layout) (s : State) : Except Fault (UInt64 × State) := do
  unless l.valid do throw .badLayout
  let ((x, n), reads) ← (scan (fun i => fetch (l.buffer + i)) 8 0 0).run s
  let final ← effect reads ⟨.store, .result, l.result, 8, x.toNat⟩
  return (n.toUInt64, final)

end Silmaril.Machine.Ghidra.Varint.Codec.Expected
