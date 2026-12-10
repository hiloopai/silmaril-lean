module

public import Silmaril.Semantics.Relational.ForeignKey.Thms

/-! Typed edits of each FK's two bag projections. Deltas are computed
by testing one child or scanning children of one parent. -/

@[expose] public section

namespace Silmaril.Relational.ForeignKey

variable {C P K DB : Type}

abbrev Rows (C P : Type) := List C × List P

/-- No child referencing the inserted/deleted key has a surviving witness. -/
def Exclusive (r : Relation C P K) (cs : List C) (ps : List P) (p : P) : Prop :=
  ∀ c ∈ cs, r.references c p = true → ∀ q ∈ ps, r.witness c q = false

/-- The endpoints constrain the entire projection, including multiplicity.
Reverse an insertion for deletion. Chain edits for updates and side effects. -/
inductive Edit (r : Relation C P K) : Rows C P → Rows C P → Type where
  | child (cs ps c) : Edit r (cs, ps) (c :: cs, ps)
  | parent (cs ps p) (exclusive : Exclusive r cs ps p) : Edit r (cs, ps) (cs, p :: ps)
  | reorder {a b} (children : a.1.Perm b.1) (parents : a.2.Perm b.2) : Edit r a b
  | reverse {a b} (step : Edit r a b) : Edit r b a
  | seq {a b d} (first : Edit r a b) (next : Edit r b d) : Edit r a d

def Edit.delta {r : Relation C P K} {a b : Rows C P} : Edit r a b → Int
  | .child _ ps c => if r.ok ps c then 0 else 1
  | .parent cs _ p _ => -((cs.filter fun c => r.references c p).length : Int)
  | .reorder .. => 0
  | .reverse h => -h.delta
  | .seq x y => x.delta + y.delta

def Edge.project (e : Edge DB) (db : DB) : Rows e.Child e.Parent :=
  (e.children db, e.parents db)

/-- One typed edit per edge, including unchanged and self-referencing edges. -/
inductive Plan (before after : DB) : List (Edge DB) → Type 1 where
  | nil : Plan before after []
  | cons (e : Edge DB) {es} (edit : Edit e.relation (e.project before) (e.project after))
      (rest : Plan before after es) : Plan before after (e :: es)

def Plan.events {a b : DB} {edges : List (Edge DB)} : Plan a b edges → List Change
  | .nil => []
  | .cons e edit rest => ⟨e.deferred, edit.delta⟩ :: rest.events

end Silmaril.Relational.ForeignKey
