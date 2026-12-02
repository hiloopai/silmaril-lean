module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational

open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Separate)

/-- A write-only cyclic footprint needs stable per-side write permits and
related public bytes. The value of a byte may change on either side. -/
structure Frame (m : Model) (footprint : Footprint) (t s : Sparse.State) : Prop where
  target : Permits footprint t
  source : Permits footprint s
  publicByte : ∀ p ∈ footprint, PublicAt m.scalarRel t.heap s.heap p.location

/-- The ordinary footprint list contains an empty placeholder at each
cyclic index. Ordinary and pending fork slots keep their strict policy.
Cyclic footprints are fixed in the layout and disjoint from every other
peer's footprint. They may overlap the caller's allowed stores. -/
structure Footprints (m : Model) (loops : Layout) (fs : List Footprint) : Prop where
  ordinary : Policy m fs
  separate : ∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint, Separate m p
  apart : ∀ {j k : Nat} {loop : Site} {fp : Footprint}, loops.at j = some loop → fs[k]? = some fp →
    ∀ {p q : Sparse.Place}, p ∈ loop.footprint → q ∈ fp → p.location.1 ≠ q.location.1
  disjoint : ∀ {j k left right}, loops.at j = some left → loops.at k = some right →
    j ≠ k → ∀ {p q : Sparse.Place}, p ∈ left.footprint → q ∈ right.footprint → p.location.1 ≠ q.location.1

/-- The frame is kept at the same physical index even though the finite
tree view parks the loop code and uses an empty ordinary footprint. -/
structure Slots (m : Model) (loops : Layout) (fs : List Footprint) (plans : Tree.Plans)
    (t s : Pool) : Prop where
  atSlot : ∀ {j loop}, loops.at j = some loop →
    fs[j]? = some [] ∧ plans[j]? = some none ∧
    Cycling loop t.threads[j + 1]? s.threads[j + 1]? ∧ Frame m loop.footprint t.state s.state

/-- Incoming cyclic code and per-side permissions. Public byte agreement
and freshness of the caller's pointer cell follow from literal entry. -/
structure InitialSlots (loops : Layout) (fs : List Footprint) (plans : Tree.Plans) (t s : Pool) : Prop where
  atSlot : ∀ {j loop}, loops.at j = some loop →
    fs[j]? = some [] ∧ plans[j]? = some none ∧
    Cycling loop t.threads[j + 1]? s.threads[j + 1]? ∧
    Permits loop.footprint t.state ∧ Permits loop.footprint s.state

/-- Transport a caller position across a related write at an allocated
site outside its protected and private regions. -/
abbrev CallerOverwrite (m : Model) (phase : Slot → Slot → Prop) (admit : Sparse.Place → Prop) : Prop :=
  ∀ {t s : Slot} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar},
    phase t s → admit p → Separate m p → m.scalarRel v w →
    t.2.heap p.location = some oldT → s.2.heap p.location = some oldS →
    phase (t.1, OpenCall.overwrite t.2 p.location v) (s.1, OpenCall.overwrite s.2 p.location w)

/-- The checked tree relation uses the strict ordinary footprints. The
physical cyclic slots carry their separate relational frames. -/
structure Related (m : Model) (loops : Layout)
    (framedRel : List Footprint → Pool → Pool → Prop) (fs : List Footprint) (plans : Tree.Plans)
    (t s : Pool) : Prop where
  targetBound : loops.length + 1 ≤ t.threads.length
  sourceBound : loops.length + 1 ≤ s.threads.length
  tree : Tree.RelatedFor m framedRel none fs plans (park loops t) (park loops s)
  cycles : Slots m loops fs plans t s

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
