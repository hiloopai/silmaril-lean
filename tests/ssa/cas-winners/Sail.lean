module

import Silmaril.Machine.MemInterface.V2.Sail.CASWinners.Thms

/-! Concrete contenders and ordering on the actual Sail RA handler. -/

namespace Silmaril.Machine.MemInterface.V2.Sail
open Futex AtomicWord

-- On a coherent mapped zero the two issued actions can step in this order.
-- The second must see 1. It neither appends a message nor acquires the payload.
example (a : Addr) (s : RA.State Bool) (ready : Ready a s)
    (init : readWord (RA.finalMem s) a = some 0) :
    let k : AtomicWord.Cmd := ⟨a, .cas 0, 2⟩
    ∃ u v, ra false (fast a) 0 ⟨false, fast a, 0⟩ s u ∧ ra true k 1 ⟨true, k, 1⟩ u v ∧
      v.history = u.history ∧ k.acquires 1 = false := by
  intro k
  obtain ⟨u, first, ok⟩ := ra_possible (c := fast a) false ready init
  have data : readWord (RA.finalMem u) a = some 1 := (ra_update first).after
  obtain ⟨v, second, _⟩ := ra_possible (c := k) true ok data
  exact ⟨u, v, first, second, (ra_mismatch second rfl).1, rfl⟩

example (a : Addr) {s u v : RA.State Bool} {x y : Word} {e f : Event Bool}
    (first : ra false (fast a) x e s u) (second : ra true ⟨a, .cas 0, 2⟩ y f u v) :
    (x = 0 ↔ y ≠ 0) ↔ readWord (RA.finalMem s) a = some 0 := by
  simpa using CASWinners.two_comparisons (ra_update first) (ra_update second)

-- A binary CAS unlock would miss a contended 2 and lacks release ordering.
example (a : Addr) :
    let binary : AtomicWord.Cmd := ⟨a, .cas 1, 0⟩
    binary.succeeds 2 = false ∧ binary.releases = false ∧
      (unlock a).next 2 = 0 ∧ (unlock a).releases = true :=
  ⟨rfl, rfl, rfl, rfl⟩

end Silmaril.Machine.MemInterface.V2.Sail
