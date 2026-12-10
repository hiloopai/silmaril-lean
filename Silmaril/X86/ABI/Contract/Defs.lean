module

/-!
# Relational ABI contracts and location queries

The index can be a call number or a signature. Both sides use the same entry
context, arguments and initial state. Queries describe expected locations at
the boundary from the callee's perspective. They carry no implicit frame or
pointer validity assumption.
-/

@[expose] public section

namespace Silmaril.X86.ABI

/-- A nonwrapping half-open interval. Even an empty access needs a valid base. -/
structure Span (limit : Nat) where
  base : Nat
  size : Nat
  valid : base < limit ∧ base + size ≤ limit
  deriving DecidableEq, Repr

namespace Span

variable {limit m n : Nat}

def mk? (limit base size : Nat) : Option (Span limit) :=
  if h : base < limit ∧ base + size ≤ limit then some ⟨base, size, h⟩ else none

def stop (s : Span limit) : Nat := s.base + s.size

def Contains (s : Span limit) (i : Nat) : Prop := s.base ≤ i ∧ i < s.stop

instance (s : Span limit) (i : Nat) : Decidable (s.Contains i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Works also for an empty interval strictly inside the other interval. -/
def Overlaps (s : Span m) (t : Span n) : Prop :=
  max s.base t.base < min s.stop t.stop

instance (s : Span m) (t : Span n) : Decidable (s.Overlaps t) :=
  inferInstanceAs (Decidable (_ < _))

end Span

/-- Byte addresses in the 64-bit process address space. -/
abbrev ByteRange := Span (2 ^ 64)

def ByteRange.mk? (address length : Nat) : Option ByteRange :=
  Span.mk? (2 ^ 64) address length

variable {R : Type} {width : R → Nat}

/-- Names identify storage cells. Aliases use the same name and different bit intervals. -/
structure RegRange (width : R → Nat) where
  reg : R
  bits : Span (width reg)
  deriving DecidableEq, Repr

namespace RegRange

def mk? (width : R → Nat) (reg : R) (lsb count : Nat) : Option (RegRange width) :=
  (Span.mk? (width reg) lsb count).map fun bits => ⟨reg, bits⟩

/-- Low bit first, independent of byte order. -/
def extract (s : RegRange width) (get : (r : R) → BitVec (width r)) : BitVec s.bits.size :=
  (get s.reg).extractLsb' s.bits.base s.bits.size

def Contains (s : RegRange width) (r : R) (bit : Nat) : Prop :=
  s.reg = r ∧ s.bits.Contains bit

def Overlaps (s t : RegRange width) : Prop :=
  s.reg = t.reg ∧ s.bits.Overlaps t.bits

instance [DecidableEq R] (s t : RegRange width) : Decidable (s.Overlaps t) :=
  inferInstanceAs (Decidable (_ ∧ _))

end RegRange

/-- Known locations of one logical query. Completeness is relative to that
query. It implies no execution-level access bound or unlisted preservation. -/
structure Ranges (α : Type) where
  known : List α
  complete : Bool
  deriving DecidableEq, Repr

namespace Ranges

variable {α : Type}

def exact (xs : List α) : Ranges α := ⟨xs, true⟩
def empty : Ranges α := exact []
def unknown : Ranges α := ⟨[], false⟩

/-- Keep a failed range computation unresolved. -/
def ofOption : Option α → Ranges α
  | some x => exact [x]
  | none => unknown

def append (s t : Ranges α) : Ranges α :=
  ⟨s.known ++ t.known, s.complete && t.complete⟩

/-- Does any location satisfy the predicate? A negative answer needs completeness. -/
def test (s : Ranges α) (p : α → Bool) : Option Bool :=
  if s.known.any p then some true else if s.complete then some false else none

/-- Preserve all known entries. A previously exhaustive answer must stay exhaustive. -/
def Refines (fine coarse : Ranges α) : Prop :=
  coarse.known ⊆ fine.known ∧
    (coarse.complete = true → fine.complete = true ∧ fine.known ⊆ coarse.known)

end Ranges

/-- Coverage of registers and memory is independent. -/
structure Footprint (width : R → Nat) where
  registers : Ranges (RegRange width)
  memory : Ranges ByteRange
  deriving DecidableEq, Repr

namespace Footprint

def empty : Footprint width := ⟨.empty, .empty⟩
def unknown : Footprint width := ⟨.unknown, .unknown⟩

def append (s t : Footprint width) : Footprint width :=
  ⟨s.registers.append t.registers, s.memory.append t.memory⟩

def forgetMemory (s : Footprint width) : Footprint width := ⟨s.registers, .unknown⟩

def Refines (fine coarse : Footprint width) : Prop :=
  fine.registers.Refines coarse.registers ∧ fine.memory.Refines coarse.memory

def overlapsReg [DecidableEq R] (s : Footprint width) (r : RegRange width) : Option Bool :=
  s.registers.test fun t => decide (r.Overlaps t)

def overlapsMem (s : Footprint width) (r : ByteRange) : Option Bool :=
  s.memory.test fun t => decide (r.Overlaps t)

end Footprint

inductive Phase where
  | before | after
  deriving DecidableEq, Repr

inductive Direction where
  | read | write
  deriving DecidableEq, Repr

/-- Direct data, a pointer value itself, or memory reached through a pointer. -/
inductive Role where
  | value | address | pointee
  deriving DecidableEq, Repr

/-- A client may use argument indices, AST paths or simply `Unit` for fields. -/
structure Query (Field : Type) where
  field : Field
  direction : Direction
  role : Role
  deriving DecidableEq, Repr

/-- A relation with two independently queryable stages. The context can carry
entry addresses, hidden arguments, or auxiliary state needed on return. -/
structure Contract (Index Before After : Type) (width : R → Nat) where
  Arguments : Index → Type
  ReturnValue : Index → Type
  Context : Index → Type
  Field : Index → Type
  pre : (i : Index) → Before → Context i → Arguments i → Prop
  post : (i : Index) → Before → Context i → Arguments i → After → ReturnValue i → Prop
  inputs : (i : Index) → Context i → Arguments i → Query (Field i) → Footprint width
  outputs : (i : Index) → Context i → Arguments i → ReturnValue i →
    Query (Field i) → Footprint width

namespace Contract

variable {I B A : Type} (c : Contract I B A width)

def Holds (i : I) (b : B) (k : c.Context i) (x : c.Arguments i)
    (a : A) (y : c.ReturnValue i) : Prop :=
  c.pre i b k x ∧ c.post i b k x a y

def Relates (i : I) (b : B) (x : c.Arguments i) (a : A) (y : c.ReturnValue i) : Prop :=
  ∃ k, c.Holds i b k x a y

/-- State transition with the call data hidden. -/
def Step (i : I) (b : B) (a : A) : Prop :=
  ∃ x y, c.Relates i b x a y

/-- Select an index once, at entry. An unsupported selector has no modeled step. -/
def Dispatch (select : B → Option I) (b : B) (a : A) : Prop :=
  ∃ i, select b = some i ∧ c.Step i b a

/-- Combined query for a completed call. Use `inputs` directly before a result exists. -/
def locations (i : I) (k : c.Context i) (x : c.Arguments i) (y : c.ReturnValue i)
    (phase : Phase) (q : Query (c.Field i)) : Footprint width :=
  match phase with
  | .before => c.inputs i k x q
  | .after => c.outputs i k x y q

variable {B' A' : Type}

/-- Use a richer concrete state without constraining its unobserved fields. -/
def comap (before : B' → B) (after : A' → A) : Contract I B' A' width where
  Arguments := c.Arguments
  ReturnValue := c.ReturnValue
  Context := c.Context
  Field := c.Field
  pre i b := c.pre i (before b)
  post i b k x a := c.post i (before b) k x (after a)
  inputs := c.inputs
  outputs := c.outputs

/-- Pull back along possibly partial, many-to-many representations. Carry the
chosen entry witness through to the postcondition. -/
def via (before : B' → B → Prop) (after : A' → A → Prop) : Contract I B' A' width where
  Arguments := c.Arguments
  ReturnValue := c.ReturnValue
  Context i := B × c.Context i
  Field := c.Field
  pre i b k x := before b k.1 ∧ c.pre i k.1 k.2 x
  post i _ k x a y := ∃ t, after a t ∧ c.post i k.1 k.2 x t y
  inputs i k := c.inputs i k.2
  outputs i k := c.outputs i k.2

/-- A forward projection of valid calls and of the answers to shared queries.
Additional fine fields need no coarse counterpart. -/
structure Projection (fine : Contract I B' A' width) (coarse : Contract I B A width) where
  before : B' → B
  after : A' → A
  context : (i : I) → fine.Context i → coarse.Context i
  args : (i : I) → fine.Arguments i → coarse.Arguments i
  result : (i : I) → fine.ReturnValue i → coarse.ReturnValue i
  field : (i : I) → coarse.Field i → fine.Field i
  pre : ∀ i b k x, fine.pre i b k x → coarse.pre i (before b) (context i k) (args i x)
  post : ∀ i b k x a y, fine.Holds i b k x a y →
    coarse.post i (before b) (context i k) (args i x) (after a) (result i y)
  inputs : ∀ i k x f d r,
    (fine.inputs i k x ⟨field i f, d, r⟩).Refines
      (coarse.inputs i (context i k) (args i x) ⟨f, d, r⟩)
  outputs : ∀ i k x y f d r,
    (fine.outputs i k x y ⟨field i f, d, r⟩).Refines
      (coarse.outputs i (context i k) (args i x) (result i y) ⟨f, d, r⟩)

/-- Omit memory from the query interface. This leaves the relation itself unchanged. -/
def registerQueries : Contract I B A width :=
  { c with
    inputs := fun i k x q => (c.inputs i k x q).forgetMemory
    outputs := fun i k x y q => (c.outputs i k x y q).forgetMemory }

/-- Payload types can depend on the register values. For example, an output
payload can describe only the bytes reported by a short transfer. -/
structure Enrichment where
  Input : (i : I) → c.Arguments i → Type
  Output : (i : I) → c.ReturnValue i → Type
  pre : (i : I) → B → c.Context i → Sigma (Input i) → Prop
  post : (i : I) → B → c.Context i → Sigma (Input i) → A → Sigma (Output i) → Prop
  inputs : (i : I) → c.Context i → Sigma (Input i) → Query (c.Field i) → Ranges ByteRange
  outputs : (i : I) → c.Context i → Sigma (Input i) → Sigma (Output i) →
    Query (c.Field i) → Ranges ByteRange

/-- Enrich a register contract, retaining its constraints and register queries.
First use `comap` if the full state also contains memory. -/
def enrich (e : c.Enrichment) : Contract I B A width where
  Arguments i := Sigma (e.Input i)
  ReturnValue i := Sigma (e.Output i)
  Context := c.Context
  Field := c.Field
  pre i b k x := c.pre i b k x.1 ∧ e.pre i b k x
  post i b k x a y := c.post i b k x.1 a y.1 ∧ e.post i b k x a y
  inputs i k x q := ⟨(c.inputs i k x.1 q).registers, e.inputs i k x q⟩
  outputs i k x y q := ⟨(c.outputs i k x.1 y.1 q).registers, e.outputs i k x y q⟩

end Contract
end Silmaril.X86.ABI
