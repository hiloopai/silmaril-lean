module

/-! Inclusion dependencies on two projections of a database. Row occurrences
are counted with multiplicity. Key components need not use symmetric equality. -/

@[expose] public section

namespace Silmaril.Relational.ForeignKey

/-- A resolved, ordered pairing of child and parent columns. Schema validity
(including nonempty, equal arities before pairing) belongs to the resolver. -/
structure Relation (Child Parent Component : Type) where
  components : List Component
  childNull : Child → Component → Bool
  parentNull : Parent → Component → Bool
  equal : Child → Parent → Component → Bool

namespace Relation

variable {C P K : Type} (r : Relation C P K)

def Exempt (c : C) : Prop := ∃ k ∈ r.components, r.childNull c k = true

def Witness (c : C) (p : P) : Prop :=
  ∀ k ∈ r.components, r.parentNull p k = false ∧ r.equal c p k = true

/-- MATCH SIMPLE. One parent row must witness the whole tuple. -/
def Satisfied (ps : List P) (c : C) : Prop :=
  r.Exempt c ∨ ∃ p ∈ ps, r.Witness c p

def Holds (cs : List C) (ps : List P) : Prop :=
  ∀ c ∈ cs, r.Satisfied ps c

def witness (c : C) (p : P) : Bool :=
  r.components.all fun k => !r.parentNull p k && r.equal c p k

/-- Non-exempt children associated with an old parent key, for actions. -/
def references (c : C) (p : P) : Bool :=
  !(r.components.any (r.childNull c)) && r.witness c p

def ok (ps : List P) (c : C) : Bool :=
  r.components.any (r.childNull c) || ps.any (r.witness c)

def violations (cs : List C) (ps : List P) : List C :=
  cs.filter fun c => !r.ok ps c

def count (cs : List C) (ps : List P) : Nat := (r.violations cs ps).length

/-- Only previously unmatched rows contribute when inserting a parent.
Reading the identity backwards gives the loss on deleting the last witness. -/
def repairs (cs : List C) (ps : List P) (p : P) : Nat :=
  ((r.violations cs ps).filter fun c => r.witness c p).length

end Relation

/-- An edge of a resolved catalog. Both projections can read the same table. -/
structure Edge (DB : Type) where
  Child : Type
  Parent : Type
  Component : Type
  relation : Relation Child Parent Component
  children : DB → List Child
  parents : DB → List Parent
  deferred : Bool

variable {DB : Type}

def Edge.count (e : Edge DB) (d : DB) : Nat :=
  e.relation.count (e.children d) (e.parents d)

def Valid (edges : List (Edge DB)) (d : DB) : Prop :=
  ∀ e ∈ edges, e.relation.Holds (e.children d) (e.parents d)

def total (edges : List (Edge DB)) (d : DB) : Nat :=
  (edges.map (·.count d)).sum

/-- Reference deltas for an atomic edit, including all of its side effects.
Computing a net change does not assert that the initial snapshot was valid. -/
structure Change where
  deferred : Bool
  delta : Int

def changes (edges : List (Edge DB)) (before after : DB) : List Change :=
  edges.map fun e => ⟨e.deferred, (e.count after : Int) - e.count before⟩

end Silmaril.Relational.ForeignKey
