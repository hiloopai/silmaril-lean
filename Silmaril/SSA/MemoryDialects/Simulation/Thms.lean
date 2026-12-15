module

public import Silmaril.SSA.MemoryDialects.Simulation.Defs
public import Silmaril.SSA.MemoryDialects.Race.Thms
import Silmaril.Proofs.SSA.MemoryDialects.Simulation
import Silmaril.Proofs.SSA.MemoryDialects.Buffer

/-! # Finite refinement with and without race UB -/

public section
namespace Silmaril.SSA.MemoryDialects

variable {V : Type} {s s' : World V} {b b' : Buffered V} {es : List (Event V)}

theorem overlay_miss (h : Heap V) {a : Nat} {q : Buffer V}
    (miss : ∀ v, (a, v) ∉ q) : overlay h q a = h a :=
  Proofs.SSA.MemoryDialects.overlay_miss h miss

theorem view_enqueue (b : Buffered V) (t a : Nat) (v : V) :
    (b.enqueue t a v).view t = Function.update (b.view t) a (some v) :=
  Proofs.SSA.MemoryDialects.view_enqueue b t a v

theorem view_other {t u : Nat} (ne : u ≠ t) (b : Buffered V) (a : Nat) (v : V) :
    (b.enqueue t a v).view u = b.view u :=
  Proofs.SSA.MemoryDialects.view_other ne b a v

/-- Propagation can change a foreign view. It never changes the writer's own view. -/
theorem view_flush {t a : Nat} {v : V} {rest : Buffer V}
    (head : b.queue t = (a, v) :: rest) :
    (Buffered.mk (b.shared.put a v) (Function.update b.queue t rest)).view t = b.view t :=
  Proofs.SSA.MemoryDialects.view_flush head

theorem realizes_embed (s : World V) : Realizes s.embed s :=
  Proofs.SSA.MemoryDialects.realizes_embed s

theorem Realizes.view (rel : Realizes b s) {t a : Nat} (sole : b.sole t a) :
    s.heap a = b.view t a :=
  Proofs.SSA.MemoryDialects.realizes_view rel sole

theorem Realizes.drained (rel : Realizes b s) (empty : b.drained) : b.shared = s :=
  Proofs.SSA.MemoryDialects.realizes_drained rel empty

theorem Realizes.flush (rel : Realizes b s) (flush : Flush b b') : Realizes b' s :=
  Proofs.SSA.MemoryDialects.realizes_flush rel flush

variable [DecidableEq V]

/-- Even stores to an unrelated cell block the issue of a release or a fork. -/
theorem sync_requires_empty {t : Nat} {op : Sync} (issue : TSOStep b (.sync t op) b') :
    b.queue t = [] := by
  cases issue with | sync empty _ => exact empty

theorem path_valid (path : (tso V).Path b es b') (valid : b.valid) : b'.valid :=
  Proofs.SSA.MemoryDialects.path_valid path valid

theorem reachable_valid (path : (tso V).Path s.embed es b) : b.valid :=
  path_valid path (by simp [Buffered.valid, World.embed])

/-- No race assumption. The TSO endpoint has empty queues. -/
theorem embed_path (path : (sc V).Path s es s') : (tso V).Path s.embed es s'.embed :=
  Proofs.SSA.MemoryDialects.embed_path path

/-- Per-trace DRF-SC, including unfinished prefixes and unpropagated stores. -/
theorem raceFree_simulation (path : (tso V).Path s.embed es b) (free : ¬ Race .conflicts es) :
    ∃ s', (sc V).Path s es s' ∧ Realizes b s' :=
  Proofs.SSA.MemoryDialects.raceFree_simulation path free

theorem raceFree_drained (path : (tso V).Path s.embed es b)
    (free : ¬ Race .conflicts es) (empty : b.drained) : (sc V).Path s es b.shared :=
  Proofs.SSA.MemoryDialects.raceFree_drained path free empty

theorem raceFree_finishes {o : Semantics.Operational.Outcome (Heap V)}
    (free : ¬ Race .conflicts es) :
    (tso V).Finishes s.embed es o ↔ (sc V).Finishes s es o :=
  Proofs.SSA.MemoryDialects.raceFree_finishes free

theorem allows_sc_tso {p : RacePolicy} {prefixes : List (Event V) → Prop}
    {o : Semantics.Operational.Outcome (Heap V)} (h : allows (sc V) p prefixes s es o) :
    allows (tso V) p prefixes s.embed es o :=
  Proofs.SSA.MemoryDialects.allows_sc_tso h

/-- Exclusive ownership certificates for the client's prefixes remove UB and
give precisely the legal SC completions, including the heap. -/
theorem owned_allows {prefixes : List (Event V) → Prop} {p : RacePolicy}
    {o : Semantics.Operational.Outcome (Heap V)}
    (cert : ∀ log, prefixes log → ∃ before after, Owns before log after) :
    allows (tso V) p prefixes s.embed es o ↔ prefixes es ∧ (sc V).Finishes s es o :=
  Proofs.SSA.MemoryDialects.owned_allows cert

end Silmaril.SSA.MemoryDialects
