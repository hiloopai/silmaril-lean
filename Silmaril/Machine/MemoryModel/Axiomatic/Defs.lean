module

public import Mathlib.Logic.Relation

/-!
# A finite execution-graph interface for C11-style axioms

The carrier is `Fin n`, so concrete graphs can be written as finite literals and later
enumerated by an SMT backend. Every relation is oriented from source to target. Thus
`rf w r` means that read `r` takes its value from write `w`, while `co w w'` means that
`w` precedes `w'` in the modification order of one scalar location.

The first RC11 fragment has scalar events, explicit initialization events, program order,
reads-from, per-location coherence and derived from-reads. Well-formedness requires one
value-matching rf source per read, strict transitive co with initialization first, and exact
`fr = rf⁻¹ ; co`. It checks no-thin-air and per-location coherence separately. Sequential
consistency is a separate explicit total order with a latest-write condition.

The fragment has no guarded symbolic events, dependence, fences, RMW atomicity, mixed-size
or overlapping ranges, unspecified values, or Cat parser. Those are later integration seams.
The relation closure used by every acyclicity check is `Relation.TransGen`.
-/

@[expose] public section

namespace Silmaril.Machine.MemoryModel.Axiomatic

abbrev PRel (α : Type) := α → α → Prop
abbrev BRel (n : Nat) := Fin n → Fin n → Bool

namespace Rel

variable {n : Nat} {α : Type}

def Holds (r : BRel n) (a b : Fin n) : Prop := r a b = true

def Acyclic (r : PRel α) : Prop := ∀ a, ¬ Relation.TransGen r a a

theorem acyclic_of_rank {r : PRel α} (rank : α → Nat)
    (h : ∀ a b, r a b → rank a < rank b) : Acyclic r := by
  intro a hcycle
  have path_lt : ∀ {x y}, Relation.TransGen r x y → rank x < rank y := by
    intro x y hp
    induction hp with
    | single hxy => exact h _ _ hxy
    | tail hxy hyz ih => exact Nat.lt_trans ih (h _ _ hyz)
  exact (Nat.lt_irrefl _ (path_lt hcycle))

def union (r s : BRel n) : BRel n := fun a b => r a b || s a b

def inter (r s : BRel n) : BRel n := fun a b => r a b && s a b

def seq (r s : BRel n) : BRel n := fun a b =>
  (List.finRange n).any fun c => r a c && s c b

/-- Converse of a finite Boolean relation. -/
def inv (r : BRel n) : BRel n := fun a b =>
  (List.finRange n).any fun c => r b c && c == a

theorem union_iff {r s : BRel n} {a b : Fin n} :
    union r s a b = true ↔ r a b = true ∨ s a b = true := by
  simp [union]

theorem inter_iff {r s : BRel n} {a b : Fin n} :
    inter r s a b = true ↔ r a b = true ∧ s a b = true := by
  simp [inter]

theorem seq_elim {r s : BRel n} {a b : Fin n} (h : seq r s a b = true) :
    ∃ c, r a c = true ∧ s c b = true := by
  simp only [seq, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨c, -, h₁, h₂⟩ := h
  exact ⟨c, h₁, h₂⟩

end Rel

/-! ## Events and graph witnesses -/

inductive Mode where
  | na
  | relaxed
  | release
  | acquire
  | acqRel
  | seqCst
  deriving DecidableEq, Repr

inductive Kind where
  | read
  | write
  deriving DecidableEq, Repr

structure Event where
  thread : Nat
  index : Nat
  kind : Kind
  location : Nat
  value : Nat
  mode : Mode
  init : Bool := false
  deriving DecidableEq, Repr

def Event.isRead (e : Event) : Bool := e.kind == .read
def Event.isWrite (e : Event) : Bool := e.kind == .write
def Event.isRelease (e : Event) : Bool :=
  e.mode == .release || e.mode == .acqRel || e.mode == .seqCst
def Event.isAcquire (e : Event) : Bool :=
  e.mode == .acquire || e.mode == .acqRel || e.mode == .seqCst
def Event.isSC (e : Event) : Bool := e.mode == .seqCst

structure Graph (n : Nat) where
  event : Fin n → Event
  po : BRel n
  rf : BRel n
  co : BRel n

namespace Graph

variable {n : Nat}

structure Witness (g : Graph n) where
  fr : BRel n

def sameLocation (g : Graph n) : BRel n := fun a b =>
  decide ((g.event a).location = (g.event b).location)

def sw (g : Graph n) : BRel n := fun w r =>
  g.rf w r && (g.event w).isWrite && (g.event r).isRead &&
    (g.event w).isRelease && (g.event r).isAcquire

def hbBase (g : Graph n) : BRel n := Rel.union g.po (g.sw)

def hb (g : Graph n) : PRel (Fin n) := Relation.TransGen (Rel.Holds g.hbBase)

def hbLoc (g : Graph n) : PRel (Fin n) := fun a b =>
  g.hb a b ∧ (g.event a).location = (g.event b).location

def communication (g : Graph n) (w : Witness g) : BRel n :=
  Rel.union g.rf (Rel.union g.co w.fr)

/-- The exact from-reads relation `rf⁻¹ ; co`. -/
def fromReads (g : Graph n) : BRel n := Rel.seq (Rel.inv g.rf) g.co

/-- Executable witness well-formedness for the supported scalar scope.

Initialization events are explicit writes, one per touched location. Program order does not
include initialization events. Reads have exactly one rf source, the source has the same
location and value, and `fr` is exactly `rf⁻¹ ; co`. Coherence is a strict transitive total
order on writes of each location and puts its initialization write first.
-/
def wellFormed (g : Graph n) (w : Witness g) : Bool :=
  (List.finRange n).all (fun a => (List.finRange n).all (fun b =>
    !g.po a b || decide ((g.event a).thread = (g.event b).thread))) &&
  (List.finRange n).all (fun a => (List.finRange n).all (fun b =>
    !g.po a b || (!(g.event a).init && !(g.event b).init))) &&
  (List.finRange n).all (fun a =>
    !(g.event a).init || (g.event a).isWrite) &&
  (List.finRange n).all (fun a => (List.finRange n).all (fun b =>
    !((g.event a).init && (g.event b).init &&
      decide ((g.event a).location = (g.event b).location)) || a == b)) &&
  (List.finRange n).all (fun a =>
    !((g.event a).isRead || (g.event a).isWrite) ||
      (List.finRange n).any (fun i =>
        (g.event i).init && decide ((g.event i).location = (g.event a).location))) &&
  (List.finRange n).all (fun a => (List.finRange n).all (fun b =>
    !((g.event a).init && (g.event b).isWrite && !(g.event b).init &&
      decide ((g.event a).location = (g.event b).location)) || g.co a b)) &&
  (List.finRange n).all (fun a => (List.finRange n).all (fun b =>
    !g.rf a b || ((g.event a).isWrite && (g.event b).isRead &&
      decide ((g.event a).location = (g.event b).location) &&
      decide ((g.event a).value = (g.event b).value)))) &&
  (List.finRange n).all (fun r =>
    !(g.event r).isRead ||
      (List.finRange n).any (fun w' => g.rf w' r) &&
      (List.finRange n).all (fun w₁ => (List.finRange n).all (fun w₂ =>
        !(g.rf w₁ r && g.rf w₂ r) || w₁ == w₂))) &&
  (List.finRange n).all (fun a => (List.finRange n).all (fun b =>
    !g.co a b || ((g.event a).isWrite && (g.event b).isWrite &&
      decide ((g.event a).location = (g.event b).location)))) &&
  (List.finRange n).all (fun a => !g.co a a) &&
  (List.finRange n).all (fun a => (List.finRange n).all (fun b =>
    (List.finRange n).all (fun c => !(g.co a b && g.co b c) || g.co a c))) &&
  (List.finRange n).all (fun a => (List.finRange n).all (fun b =>
    !((g.event a).isWrite && (g.event b).isWrite &&
      decide ((g.event a).location = (g.event b).location) && !(a == b)) ||
      g.co a b || g.co b a)) &&
  (List.finRange n).all (fun a => (List.finRange n).all (fun b =>
    (w.fr a b == g.fromReads a b))) &&
  (List.finRange n).all (fun a => (List.finRange n).all (fun b =>
    !w.fr a b || ((g.event a).isRead && (g.event b).isWrite &&
      decide ((g.event a).location = (g.event b).location))))

def noThinAir (g : Graph n) : Prop :=
  Rel.Acyclic (fun a b => g.hb a b ∨ Rel.Holds g.rf a b)

def coherent (g : Graph n) (w : Witness g) : Prop :=
  Rel.Acyclic (fun a b => g.hbLoc a b ∨ Rel.Holds w.fr a b ∨ Rel.Holds g.co a b)

def rc11 (g : Graph n) (w : Witness g) : Prop :=
  g.wellFormed w = true ∧ g.noThinAir ∧ g.coherent w

/-! ## Explicit sequential-consistency order -/

structure SCOrder (g : Graph n) where
  order : BRel n
  irrefl : ∀ a, order a a = false
  trans : ∀ a b c, order a b = true → order b c = true → order a c = true
  total : ∀ a b, a ≠ b → order a b = true ∨ order b a = true
  po_le : ∀ a b, g.po a b = true → order a b = true
  co_le : ∀ a b, g.co a b = true → order a b = true
  /-- Every reads-from source precedes its read. -/
  rf_before : ∀ w r, g.rf w r = true → order w r = true
  /-- A write before a read is no later than the write read by that read. -/
  latest : ∀ w r, g.rf w r = true →
    ∀ w', (g.event w').isWrite = true → (g.event w').location = (g.event r).location →
      order w' r = true → order w' w = true ∨ w' = w

def sc (g : Graph n) (w : Witness g) : Prop :=
  g.wellFormed w = true ∧ ∃ o : SCOrder g, Rel.Acyclic (Rel.Holds o.order)

/-! ## Named checks and fault reporting -/

inductive Fault where
  | illFormed
  | noThinAirCycle
  | coherenceCycle
  | missingSCOrder
  deriving DecidableEq, Repr

noncomputable def checkFaults (g : Graph n) (w : Witness g) : List Fault := by
  classical
  exact (if g.wellFormed w then [] else [Fault.illFormed]) ++
      (if g.noThinAir then [] else [Fault.noThinAirCycle]) ++
      (if g.coherent w then [] else [Fault.coherenceCycle])

end Graph

end Silmaril.Machine.MemoryModel.Axiomatic
