module

public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Defs

/-!
# Selectable bulk operations on shared Sail state

Addresses are resolved byte locations. All arithmetic on spans is unbounded.
See [the contract](README.md) for the observation boundary and guard obligations.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk

open CategoryTheory

inductive Kind where
  | memset | memcpy | memmove
  deriving DecidableEq, Repr

/-- Three independent switches, including the empty vocabulary. -/
structure Mask where
  set : Bool
  copy : Bool
  move : Bool
  deriving DecidableEq, Repr

def Mask.has (m : Mask) : Kind → Bool
  | .memset => m.set
  | .memcpy => m.copy
  | .memmove => m.move

def Mask.all : Mask := ⟨true, true, true⟩
def Mask.empty : Mask := ⟨false, false, false⟩

instance : LE Mask := ⟨fun a b => ∀ k, a.has k = true → b.has k = true⟩

inductive Op where
  | memset (value : Int)
  | memcpy (src : Nat)
  | memmove (src : Nat)
  deriving DecidableEq, Repr

def Op.kind : Op → Kind
  | .memset _ => .memset
  | .memcpy _ => .memcpy
  | .memmove _ => .memmove

structure Call where
  dst : Nat
  op : Op
  count : Nat
  deriving DecidableEq, Repr

/-- UB labels the first invalid call. It is not a C return value. -/
inductive Fault where
  | destination | source | overlap | race
  deriving DecidableEq, Repr

inductive Outcome where
  | ok (dst : Nat)
  | ub (why : Fault)
  | error
  deriving DecidableEq, Repr

abbrev api (m : Mask) : Interface :=
  ⟨{c : Call // m.has c.op.kind = true}, fun _ => Outcome⟩

abbrev Event (T : Type) := T × Call × Outcome

variable {I A : Interface.{0, 0}} {T E F S α : Type} {a b : Mask}

abbrev Model (I : Interface.{0, 0}) (T E : Type) (m : Mask) :=
  Extension.Extended I (api m) T E (Event T)

/-- A simulation of both handlers also simulates their tagged union. -/
def combined (I A : Interface.{0, 0}) (T E F : Type) :
    Extension.Extended I A T E F ⥤ Extension.Model (Extension.sum I A) T (E ⊕ F) where
  obj X := ⟨X.base.State, X.handle, X.base.env⟩
  map f := ⟨f.base.fn, by
    intro t c r e s u h
    cases c <;> cases e
    all_goals first | exact f.base.handles h | exact f.extra h | exact h.elim, f.base.steps⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def widen (h : a ≤ b) : Interface.Hom (api a) (api b) :=
  ⟨fun c => ⟨c.val, h _ c.property⟩, fun _ r => r⟩

/-- Keep every base request, environment tick and state map. -/
def reduct (I : Interface.{0, 0}) (T E : Type) (h : a ≤ b) :
    Model I T E b ⥤ Model I T E a where
  obj X := ⟨X.base, fun t c => X.extra t ((widen h).cmdMap c)⟩
  map f := ⟨f.base, fun p => f.extra p⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def forget (I : Interface.{0, 0}) (T E : Type) (m : Mask) :=
  Extension.forget I (api m) T E (Event T)

/-! ## Snapshot and in-place byte loop -/

abbrev Heap (α : Type) := Nat → α

/-- Optional object-representation metadata. A copy never interprets the bits. -/
structure Cell (P : Type) where
  bits : BitVec 8
  initialized : Bool
  provenance : Option P
  deriving DecidableEq, Repr

def Cell.fresh {P : Type} (v : BitVec 8) : Cell P := ⟨v, true, none⟩

inductive Input (α : Type) where
  | constant (v : α)
  | bytes (src : Nat)

def Op.input (fresh : BitVec 8 → α) : Op → Input α
  | .memset v => .constant (fresh (BitVec.ofInt 8 v))
  | .memcpy s | .memmove s => .bytes s

def Input.get (q : Input α) (h : Heap α) (i : Nat) : α :=
  match q with
  | .constant v => v
  | .bytes s => h (s + i)

def Input.backward (q : Input α) (d : Nat) : Bool :=
  match q with
  | .constant _ => false
  | .bytes s => decide (s < d)

/-- Snapshot semantics for offsets in [k, k+n). -/
def paint (q : Input α) (d k n : Nat) (h : Heap α) : Heap α :=
  fun x => if d + k ≤ x ∧ x < d + k + n then q.get h (x - d) else h x

def put (h : Heap α) (a : Nat) (v : α) : Heap α :=
  fun x => if x = a then v else h x

/-- The recursive call visits all but the last offset. Each read uses the
current heap, including all preceding writes. -/
def walk (back : Bool) (q : Input α) (d k : Nat) : Nat → Heap α → Heap α
  | 0, h => h
  | n+1, h =>
    let u := walk back q d (if back then k+1 else k) n h
    let i := if back then k else k+n
    put u (d+i) (q.get u i)

/-- Ordered replay with an arbitrary relation for each byte iteration. -/
def Chain (step : Nat → S → S → Prop) (back : Bool) (k : Nat) : Nat → S → S → Prop
  | 0, s, u => s = u
  | n+1, s, u => ∃ v, Chain step back (if back then k+1 else k) n s v ∧
      step (if back then k else k+n) v u

def disjoint (d s n : Nat) : Bool := decide (d + n ≤ s ∨ s + n ≤ d)

/-! ## Guarded call boundary -/

/-- A race witness is distinct from lack of evidence for isolation. -/
inductive Access where
  | isolated | blocked | raced | unsupported
  deriving DecidableEq, Repr

/-- Span predicates include lifetime, object bounds and permissions.
The common gate applies to both copy operations. -/
structure Policy where
  limit : Nat
  readable : Nat → Nat → Bool
  writable : Nat → Nat → Bool
  access : Nat → Option Nat → Nat → Access

def Op.source : Op → Option Nat
  | .memset _ => none
  | .memcpy s | .memmove s => some s

/-- No modular wrap. Even empty spans need a representable, permitted pointer. -/
def Policy.valid (p : Policy) (perm : Nat → Nat → Bool) (x n : Nat) : Bool :=
  decide (x < p.limit ∧ x + n ≤ p.limit) && perm x n

def Policy.check (p : Policy) (c : Call) : Option Outcome :=
  let s := c.op.source
  if !p.valid p.writable c.dst c.count then some (.ub .destination)
  else if s.any (fun x => !p.valid p.readable x c.count) then some (.ub .source)
  else if c.op.kind == .memcpy && s.any (fun x => !disjoint c.dst x c.count) then
    some (.ub .overlap)
  else match p.access c.dst s c.count with
    | .isolated => some (.ok c.dst)
    | .blocked => none
    | .raced => some (.ub .race)
    | .unsupported => some .error

/-- A lens onto the byte component of a base state. The lens laws ensure
readback, empty-call identity and coherent successive replacement. -/
structure Port (T S α : Type) where
  view : S → Heap α
  replace : S → Heap α → S
  readback : ∀ s h, view (replace s h) = h
  unchanged : ∀ s, replace s (view s) = s
  overwrite : ∀ s h h', replace (replace s h) h' = replace s h'
  fresh : BitVec 8 → α
  policy : T → S → Policy

def Port.run (p : Port T S α) (update : Input α → Nat → Nat → Heap α → Heap α)
    (t : T) (c : Call) (s : S) : Option (Outcome × S) :=
  ((p.policy t s).check c).map fun r =>
    match r with
    | .ok _ => (r, p.replace s (update (c.op.input p.fresh) c.dst c.count (p.view s)))
    | _ => (r, s)

def Port.spec (p : Port T S α) := p.run fun q d n => paint q d 0 n

def Port.loop (p : Port T S α) := p.run fun q d n => walk (q.backward d) q d 0 n

/-- UB and errors remain visible. A blocked call has no transition. -/
abbrev attach (m : Mask) (M : Extension.Model I T E) (p : Port T M.State α) : Model I T E m :=
  ⟨M, fun t c r e s u => e = (t, c.val, r) ∧ p.spec t c.val s = some (r, u)⟩

/-- Fully expanded preconditions for a normal return. -/
structure Allowed (p : Policy) (c : Call) : Prop where
  dst : p.valid p.writable c.dst c.count = true
  src : ∀ x, c.op.source = some x → p.valid p.readable x c.count = true
  nonalias : ∀ x, c.op = .memcpy x → disjoint c.dst x c.count = true
  access : p.access c.dst c.op.source c.count = .isolated

/-- Each iteration of the move implementation uses an actual guarded
one-byte memcpy. Equal pointers use no calls. -/
def Pieces (p : Port T S α) (t : T) (d x n : Nat) (s u : S) : Prop :=
  if d = x then s = u else
    Chain (fun i a b => p.spec t ⟨d+i, .memcpy (x+i), 1⟩ a = some (.ok (d+i), b))
      (decide (x < d)) 0 n s u

/-- Sufficient structural conditions to lift a base simulation. The cell
map may forget metadata if the two guard policies still agree. -/
structure Compatible {β : Type} {M N : Extension.Model I T E}
    (f : M ⟶ N) (p : Port T M.State α) (q : Port T N.State β) (g : α → β) : Prop where
  view : ∀ s, q.view (f.fn s) = g ∘ p.view s
  replace : ∀ s h, f.fn (p.replace s h) = q.replace (f.fn s) (g ∘ h)
  fresh : ∀ b, g (p.fresh b) = q.fresh b
  policy : ∀ t s, q.policy t (f.fn s) = p.policy t s

end Silmaril.Machine.MemInterface.V2.Sail.Bulk
