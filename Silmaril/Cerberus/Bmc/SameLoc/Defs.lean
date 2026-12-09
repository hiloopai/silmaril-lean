module

public import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs

/-! Evaluated `same_loc_asserts` for the pinned BMC PNVI address sort. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.SameLoc

open Cat BaseWitness

/-- A value of `Addr_PNVI`, not `Ptr_PNVI`. The sole constructor field is a
Z3 integer index; the pointer's provenance is not an address field. -/
structure Address where
  index : Int
  deriving DecidableEq, Repr

/-- Evaluated `getAddr` and `getAddrMax`, not an allocation or a size. -/
structure Span where
  base : Address
  max : Address
  deriving Repr

/-- `PointerSort.addr_subset` tests a point, not a second span. Both bounds
are inclusive, unlike the allocator's ordinary validity test. -/
def Span.contains (s : Span) (x : Address) : Prop :=
  s.base.index ≤ x.index ∧ x.index ≤ s.max.index

instance (s : Span) (x : Address) : Decidable (s.contains x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The `reads × reads`, `writes × writes`, `writes × reads`, and `reads × writes`
cases are independent: an RMW participates as both. -/
def Reads (a b : Kind) : Prop := a.isRead = true ∧ b.isRead = true
def Writes (a b : Kind) : Prop := a.isWrite = true ∧ b.isWrite = true
def Mixed (a b : Kind) : Prop := a.isRead = true ∧ b.isWrite = true

def Covered (a b : Kind) : Prop := Reads a b ∨ Writes a b ∨ Mixed b a ∨ Mixed a b

/-- Pointwise equations after the source's address expressions have been evaluated.
In the mixed cases only the write's maximum is used. -/
def Equations (a b : Kind) (x y : Span) (loc : Bool) : Prop :=
  (Reads a b → (loc = true ↔ x.base = y.base)) ∧
  (Writes a b → (loc = true ↔ y.contains x.base ∨ x.contains y.base)) ∧
  (Mixed b a → (loc = true ↔ x.contains y.base)) ∧
  (Mixed a b → (loc = true ↔ y.contains x.base)) ∧
  (¬ Covered a b → loc = false)

/-- Each enabled equation contributes its own check, even if several are enabled. -/
def checkPair (a b : Kind) (x y : Span) (loc : Bool) : Bool :=
  let rr := a.isRead && b.isRead
  let ww := a.isWrite && b.isWrite
  let wr := b.isRead && a.isWrite
  let rw := a.isRead && b.isWrite
  let inY := decide (y.contains x.base)
  let inX := decide (x.contains y.base)
  (!rr || (loc == decide (x.base = y.base))) &&
  (!ww || (loc == (inY || inX))) &&
  (!wr || (loc == inX)) &&
  (!rw || (loc == inY)) &&
  (rr || ww || wr || rw || !loc)

variable {n : Nat}

/-- Entries of `span` for nonmemory events are unused. Neither initial status
nor guards restrict the pairs checked. -/
def check (kind : Fin n → Kind) (span : Fin n → Span) (loc : Matrix n) : Bool :=
  (vertices n).all fun a => (vertices n).all fun b =>
    checkPair (kind a) (kind b) (span a) (span b) (loc a b)

/-- Propose the disjunction of all enabled right-hand sides. This is the only
possible answer if they agree; otherwise the checker rejects the proposal. -/
def propose (a b : Kind) (x y : Span) : Bool :=
  let inY := decide (y.contains x.base)
  let inX := decide (x.contains y.base)
  (a.isRead && b.isRead && decide (x.base = y.base)) ||
  (a.isWrite && b.isWrite && (inY || inX)) ||
  (b.isRead && a.isWrite && inX) ||
  (a.isRead && b.isWrite && inY)

def build (kind : Fin n → Kind) (span : Fin n → Span) : Option (Matrix n) :=
  let loc := fun a b => propose (kind a) (kind b) (span a) (span b)
  if check kind span loc then some loc else none

/-- Check the actual matrix and kinds consumed by the base witness checker. -/
def checkWitness (w : Witness n) (span : Fin n → Span) : Bool :=
  check w.kind span w.sameLoc

/-- Preserve the candidate's metadata, RF choices, clocks and values; replace
only its location matrix, and only when every location equation holds. -/
def buildCandidate (c : ConcreteRC11.Candidate n) (span : Fin n → Span) :
    Option (ConcreteRC11.Candidate n) :=
  (build c.witness.kind span).map fun loc => { c with sameLoc := loc }

end Silmaril.Cerberus.Bmc.SameLoc
