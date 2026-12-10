module

public import Silmaril.X86.ABI.Linux.Types
public import Silmaril.Process.Memory

/-! Finite observations of user memory. Lengths and address arithmetic use
natural numbers throughout. No wrapping addition is used to chase pointers. -/

@[expose] public section

namespace Silmaril.X86.ABI.Linux

abbrev Bytes := List Process.Byte
abbrev Payload (n : Nat) := { bytes : Bytes // bytes.length = n }

/-- A partial snapshot. Missing payloads never stand for zero-filled memory. -/
abbrev Snapshot := Nat → (n : Nat) → Option (Payload n)

def Snapshot.empty : Snapshot := fun _ _ => none

def Snapshot.ofReader (f : Nat → Nat → Option Bytes) : Snapshot := fun p n => do
  let bs ← f p n
  if h : bs.length = n then some ⟨bs, h⟩ else none

def Snapshot.ofMemory (mem : Process.Memory) (access : Process.Access) : Snapshot :=
  .ofReader (mem.readWith access)

/-- Check write permission at entry and inspect the final backing store.
No read permission or preservation of mappings on return is required. -/
def Snapshot.written (before after : Process.Memory) : Snapshot :=
  .ofMemory { before with bytes := after.bytes } .write

def Snapshot.ofBytes (base : Nat) (bytes : Bytes) : Snapshot :=
  .ofReader fun p n =>
    if base ≤ p then some ((bytes.drop (p - base)).take n) else none

def little (bs : Bytes) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

def Mode.addressLimit (m : Mode) : Nat := 2 ^ (8 * m.pointerBytes)

/-- Nonempty half-open interval, within the user pointer representation. -/
structure Span (m : Mode) where
  base : Nat
  size : Nat
  positive : 0 < size
  fits : base + size ≤ m.addressLimit
  deriving Repr, DecidableEq

inductive Direction where
  | input | output | inout
  deriving Repr, BEq, DecidableEq

def Direction.reads (d : Direction) : Bool := d != .output
def Direction.writes (d : Direction) : Bool := d != .input

/-- Record names retain the entry declaration's spelling. Array strides
are byte distances, including any padding. -/
inductive Layout where
  | bytes | cstring
  | record (name : String)
  | array (element : String) (stride : Nat)
  | pointer (bytes : Nat)
  /-- Expected 64-bit value in newly allocated storage. -/
  | shadowToken (expected : BitVec 64)
  deriving Repr, DecidableEq

structure Area (m : Mode) where
  slot : Slot
  direction : Direction
  layout : Layout
  span : Span m
  before : Option (Payload span.size)
  after : Option (Payload span.size)
  deriving Repr

/-- These are obligations, never empty footprints. -/
inductive Reason where
  | nullPointer | overflow | missingInput | missingOutput | terminator | traversalLimit
  | negativeSize | resultNeeded | partialOnError
  | metadataOverlap
  | possibleAttempt (index : Nat)
  | command (name : String) (value : Nat)
  | external (what : String)
  | unknownSelector (eax : BitVec 32)
  deriving Repr, DecidableEq

structure Obligation where
  slot : Option Slot
  address : Option Nat
  reason : Reason
  deriving Repr, DecidableEq

/-- Virtual address space operations are separate from copying bytes. -/
inductive Effect (m : Mode) where
  | object (area : Area m) (children : List (Effect m))
  | virtual (operation : String) (span : Span m)
  | pending (issue : Obligation)
  deriving Repr

abbrev Footprint (m : Mode) := List (Effect m)

def Effect.areas {m : Mode} : Effect m → List (Area m)
  | .object a children => a :: children.flatMap Effect.areas
  | _ => []

def Effect.issues {m : Mode} : Effect m → List Obligation
  | .pending issue => [issue]
  | .object _ children => children.flatMap Effect.issues
  | _ => []

def Effect.mappings {m : Mode} : Effect m → List (String × Span m)
  | .virtual op span => [(op, span)]
  | .object _ children => children.flatMap Effect.mappings
  | _ => []

def Footprint.reads {m : Mode} (f : Footprint m) : List (Area m) :=
  (f.flatMap Effect.areas).filter fun a => a.direction.reads

def Footprint.writes {m : Mode} (f : Footprint m) : List (Area m) :=
  (f.flatMap Effect.areas).filter fun a => a.direction.writes

def Footprint.issues {m : Mode} (f : Footprint m) : List Obligation :=
  f.flatMap Effect.issues

def Footprint.mappings {m : Mode} (f : Footprint m) : List (String × Span m) :=
  f.flatMap Effect.mappings

/-- Resource limits on materialization and traversal, independent of span size. -/
structure Limits where
  payload : Nat := 65536
  string : Nat := 4096
  elements : Nat := 1024

structure Query (s : Signature) where
  args : Arguments s
  result : Option (ReturnValue s) := none
  before : Snapshot := .empty
  after : Snapshot := .empty
  limits : Limits := {}

namespace Query

variable {s : Signature}

def success? (q : Query s) : Option Nat := q.result.bind ReturnValue.success?

def pending {m : Mode} (i : Slot) (p : Nat) (reason : Reason) : Footprint m :=
  [.pending ⟨some i, some p, reason⟩]

def external {m : Mode} (what : String) : Footprint m :=
  [.pending ⟨none, none, .external what⟩]

/-- Check every dereference, including reads used to discover a layout. -/
def fetch (q : Query s) (mem : Snapshot) (p n : Nat) : Option (Payload n) :=
  if p ≠ 0 ∧ p + n ≤ s.mode.addressLimit ∧ n ≤ q.limits.payload then mem p n else none

def scalar (q : Query s) (mem : Snapshot) (p n : Nat) : Option Nat :=
  (q.fetch mem p n).map fun data => little data.val

/-- The callback runs only for a representable nonempty span. -/
def object (q : Query s) (i : Slot) (p n : Nat) (d : Direction) (l : Layout)
    (children : Area s.mode → Footprint s.mode := fun _ => []) : Footprint s.mode :=
  if hn : 0 < n then
    if p = 0 then pending i p .nullPointer
    else if h : p + n ≤ s.mode.addressLimit then
      let a : Area s.mode :=
        ⟨i, d, l, ⟨p, n, hn, h⟩,
         if d.reads then q.fetch q.before p n else none,
         if d.writes && q.result.isSome then q.fetch q.after p n else none⟩
      [.object a (children a)]
    else pending i p .overflow
  else []

def virtual (m : Mode) (op : String) (p n : Nat) : Footprint m :=
  if hn : 0 < n then
    if h : p + n ≤ m.addressLimit then [.virtual op ⟨p, n, hn, h⟩]
    else [.pending ⟨none, some p, .overflow⟩]
  else []

/-- Include the first NUL in the input range. -/
def stringSize (q : Query s) (p : Nat) : Nat → Nat → Except Reason Nat
  | 0, _ => .error .terminator
  | fuel + 1, k =>
    if p + k ≥ s.mode.addressLimit then .error .overflow
    else match q.scalar q.before (p + k) 1 with
    | none => .error .missingInput
    | some 0 => .ok (k + 1)
    | some _ => q.stringSize p fuel (k + 1)

def cstring (q : Query s) (i : Slot) (p : Nat) : Footprint s.mode :=
  if p = 0 then pending i p .nullPointer
  else match q.stringSize p q.limits.string 0 with
  | .ok n => q.object i p n .input .cstring
  | .error r => pending i p r

/-- execve's null-terminated array of user pointers, each to a C string. -/
def strings (q : Query s) (i : Slot) (p : Nat) : Nat → Footprint s.mode
  | 0 => pending i p .traversalLimit
  | fuel + 1 =>
    let width := s.mode.pointerBytes
    let ptr := q.scalar q.before p width
    let head := q.object i p width .input (.pointer width) fun _ =>
      match ptr with
      | none => pending i p .missingInput
      | some 0 => []
      | some addr => q.cstring i addr
    if ptr.getD 0 = 0 then head else head ++ q.strings i (p + width) fuel

end Query

structure Iovec where
  base : Nat
  length : Nat
  deriving Repr, DecidableEq

/-- Half-open user ranges. An empty extent intersects nothing, even when
its base lies inside the other interval. Arithmetic does not wrap. -/
def Iovec.overlaps (x y : Iovec) : Bool :=
  decide (max x.base y.base < min (x.base + x.length) (y.base + y.length))

/-- Two adjacent little-endian words: base, then length. -/
def Iovec.parse (m : Mode) : Nat → Bytes → List Iovec
  | 0, _ => []
  | n + 1, bytes =>
    let w := m.pointerBytes
    ⟨little (bytes.take w), little ((bytes.drop w).take w)⟩ ::
      Iovec.parse m n (bytes.drop (2 * w))

/-- Logical transfer distributed in vector order, even across empty elements. -/
def Iovec.shorten : List Iovec → Nat → List Iovec
  | [], _ => []
  | v :: vs, n =>
    ⟨v.base, min v.length n⟩ :: Iovec.shorten vs (n - v.length)

def Iovec.capacity (vs : List Iovec) : Nat := (vs.map Iovec.length).sum

namespace Query

variable {s : Signature}

/-- Keep a witness when a possible write can change sizing or pointer
metadata. Use capacities here, before consulting any reported lengths. -/
def checkMetadata {m : Mode} (i : Slot) (metadata writes : List Iovec) : Footprint m :=
  match metadata.find? (fun cell => writes.any cell.overlaps) with
  | some cell => pending i cell.base .metadataOverlap
  | none => []

def vectors (q : Query s) (i : Slot) (addr count : Nat) (d : Direction)
    (transferred : Option Nat) (metadata : List Iovec := []) : Footprint s.mode :=
  let stride := 2 * s.mode.pointerBytes
  q.object i addr (count * stride) .input (.array "iovec" stride) fun a =>
    if count > q.limits.elements then pending i addr .traversalLimit
    else match a.before with
    | none => pending i addr .missingInput
    | some data =>
      let vs := Iovec.parse s.mode count data.val
      let issues := if d.writes then checkMetadata i metadata vs else []
      let used := (transferred.map (Iovec.shorten vs)).getD vs
      (used.flatMap fun v => q.object i v.base v.length d .bytes) ++ issues

/-- The receive payload is copied *before* move_addr_to_user reads the
length. The address copy itself can overwrite the reported length, as can
other rules using the same in/out size pattern (e.g. lsm_list_modules). -/
def socketOutput (q : Query s) (buf len : Slot) : Footprint s.mode :=
  let p := q.args.nat len
  let dst := q.args.nat buf
  let cell : Iovec := ⟨p, 4⟩
  let early := s.name == "recvfrom" && cell.overlaps ⟨q.args.nat 1, q.args.nat 2⟩
  (if early then pending len p .metadataOverlap else []) ++
  q.object len p 4 .inout (.record (s.field len).cType) fun a =>
    match a.before with
    | none => pending len p .missingInput
    | some bytes =>
      let cap := little bytes.val
      let reported := if q.success?.isSome then a.after.map (fun data => little data.val) else none
      let late := cell.overlaps ⟨dst, cap⟩
      -- With an unstable input the reported size is a possible extent.
      -- With an unstable output retain the whole original capacity.
      let size := if early then max cap (reported.getD cap)
        else if late then cap else min cap (reported.getD cap)
      q.object buf dst size .output .bytes ++
        (if !early && late then pending len p .metadataOverlap else []) ++
        (if q.success?.isSome && reported.isNone then pending len p .missingOutput else [])

end Query
end Silmaril.X86.ABI.Linux
