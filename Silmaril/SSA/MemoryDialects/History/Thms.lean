module

public import Silmaril.SSA.MemoryDialects.History.Defs
import Silmaril.Proofs.SSA.MemoryDialects.Frontier
import Silmaril.Proofs.SSA.MemoryDialects.Drain
import Silmaril.Proofs.SSA.MemoryDialects.History
import Silmaril.Proofs.SSA.MemoryDialects.Coherence

/-! # Finite history simulation and race-free agreement -/

public section
namespace Silmaril.SSA.MemoryDialects

variable {V : Type} {s s' : World V} {b : Buffered V} {r : History.State V}
  {es : List (Event V)}

theorem History.Endpoint.unique (valid : History.Valid r) (one : History.Endpoint r s)
    (two : History.Endpoint r s') : s = s' :=
  Proofs.SSA.MemoryDialects.History.endpoint_unique valid one two

namespace History

variable {p q : Past V}

theorem frontier_le (f : p.Finite) (a k : Nat) :
    frontier f a ≤ k ↔ ∀ x ∈ p, x.addr = a → x.rank < k :=
  Proofs.SSA.MemoryDialects.History.frontier_le f a k

theorem source_iff (base : Heap V) (f : p.Finite) (x : Write V) :
    Source base q p x.addr (some x.value) (some x) ↔
      x ∈ q ∧ frontier f x.addr ≤ x.rank + 1 :=
  Proofs.SSA.MemoryDialects.History.source_iff base f x

theorem frontier_support (f : p.Finite) :
    ∃ addresses : Finset Nat, ∀ a, frontier f a ≠ 0 → a ∈ addresses :=
  Proofs.SSA.MemoryDialects.History.frontier_support f

theorem frontier_union (f : p.Finite) (g : q.Finite) (a : Nat) :
    frontier (f.union g) a = max (frontier f a) (frontier g a) :=
  Proofs.SSA.MemoryDialects.History.frontier_union f g a

theorem frontier_publish (f : p.Finite) (x : Write V)
    (later : ∀ y ∈ p, y.addr = x.addr → y.rank < x.rank) :
    frontier (f.insert x) = Function.update (frontier f) x.addr (x.rank + 1) :=
  Proofs.SSA.MemoryDialects.History.frontier_publish f x later

theorem endpoint_exists (finite : r.issued.Finite) : ∃ s, Endpoint r s :=
  Proofs.SSA.MemoryDialects.History.endpoint_exists finite

end History

variable [DecidableEq V]

theorem History.reachable_finite (path : (ra V).Path (History.initial s) es r) : r.issued.Finite :=
  Proofs.SSA.MemoryDialects.History.reachable_finite path

theorem History.reachable_valid (path : (ra V).Path (History.initial s) es r) : History.Valid r :=
  Proofs.SSA.MemoryDialects.History.reachable_valid path

/-- Silent extension exists even for a prefix that ends with several nonempty queues. -/
theorem drain_path (path : (tso V).Path s.embed es b) :
    ∃ c, (tso V).Path b [] c ∧ (tso V).Path s.embed es c ∧ c.drained :=
  Proofs.SSA.MemoryDialects.drain_path path

/-- No race, single-writer or address-disjointness hypothesis. -/
theorem tso_to_ra (path : (tso V).Path s.embed es b) (empty : b.drained) :
    ∃ r, (ra V).Path (History.initial s) es r ∧ History.Endpoint r b.shared :=
  Proofs.SSA.MemoryDialects.History.tso_to_ra path empty

/-- Every conflict-free path is SC, even if the RA rank choices are noncanonical. -/
theorem raceFree_ra (path : (ra V).Path (History.initial s) es r) (free : ¬ Race .conflicts es) :
    ∃ s', (sc V).Path s es s' ∧ History.Endpoint r s' :=
  Proofs.SSA.MemoryDialects.History.raceFree_ra path free

end Silmaril.SSA.MemoryDialects
