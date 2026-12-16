module

import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Range.Thms
import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Litmus.Thms
import Lean

/-! # Executable endpoints, visibility guards and client composition -/

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Tests

open Silmaril.X86.MemoryModel.Tso V2.X86 Litmus

def heap : Mem := fun x => some (BitVec.ofNat 8 x)
def shift : Bulk.Call := ⟨2, .memmove 1, 3⟩
def shifted := Bulk.paint (shift.op.input some) 2 0 3 heap
def policy (_ : Bool) (_ : Mem) := Bulk.SC.privateRegion 1 5 (fun _ => true)

example : readMem shifted 1 4 = some [1,1,2,3] := by decide
example : (policy false heap).check ⟨2, .memcpy 1, 3⟩ = some (.ub .overlap) := by decide

example : TsoRun (RA.InSpan 1 4) false shift (xembed heap) (xembed shifted) ∧
    ∃ r, RaRun (RA.InSpan 1 4) false shift (RA.initial heap) r ∧ RA.finalMem r = shifted :=
  realize (policy := policy) rfl

example : readMem framed 1 3 = some [1,1,1] ∧ readMem done 1 3 = some [1,1,0] := by decide

-- Shared memory can lag behind a successful ordinary store.
def queued := enqueue (xembed zero) true 1 [1]

example : Write Control.tso true 1 1 (xembed zero) queued :=
  ⟨.store 1 _ rfl _ _, rfl, rfl, _, _, .refl, .store .., .refl⟩

example : viewMem queued true 1 = some 1 ∧ queued.memory 1 = some 0 := by decide

example : ¬ Clear (RA.InSpan 1 2) false queued := by
  intro clear
  exact clear true (by decide) (1, [1]) (by decide) 1 (by decide) (by decide)

-- A reachable RA state with a stale peer. The peer can still read
-- the old source at timestamp zero without an imported view.
def written := RA.store (RA.initial zero) true 1 [1] 1
def stale := RA.load written false 1 [0] (fun _ => 0)

example : Write RA.handler true 1 1 (RA.initial zero) written :=
  ⟨.store 1 _ rfl _ _, .store _ _ _ _ _ (by decide) rfl (fun _ _ => Nat.zero_lt_one)⟩

example : RA.finalMem written 1 = some 1 ∧ written.view false 1 = 0 := by decide

example : Read RA.handler false 1 0 written stale := by
  refine ⟨.load 1 _ rfl _, .load _ _ _ _ _ rfl ?_⟩
  intro x hx
  have : x = 1 := by simp only [RA.InSpan, List.length_singleton] at hx; omega
  subst x; decide

example : ¬ Seen (RA.InSpan 1 2) false written :=
  fun h => (by decide : ¬ written.latest 1 ≤ written.view false 1) (h 1 (by decide))

open Silmaril.SSA.RangeCSL _root_.SSA.SepAlg

-- Client rule for a move whose source and destination may overlap.
example {r f w : Heap (Option Byte)} {s u : RA.State Bool}
    (own : Owns r shift) (join : Join r f w) (eq : Agrees r (RA.finalMem s))
    (seen : Seen (domain r) false s)
    (valid : Bulk.Allowed (Bulk.SC.checked (policy false (RA.finalMem s)) (RA.finalMem s)) shift)
    (run : RaRun (domain r) false shift s u) :
    let v := Bulk.paint (shift.op.input some) 2 0 3 (RA.finalMem s)
    Join (patch r 2 3 v) f (patch w 2 3 v) ∧
      Owns (patch r 2 3 v) shift ∧ Agrees (patch r 2 3 v) (RA.finalMem u) :=
  Returns.patch id own join eq (ra_returns own.covers seen valid run).2

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ra_returns, ``ra_acquire, ``ra_release, ``tso_returns, ``tso_drained,
      ``tso_fenced, ``of_sc, ``of_tso, ``realize, ``Owns.covers, ``Returns.patch,
      ``Litmus.tso_mixed, ``Litmus.ra_mixed, ``Litmus.endpoints, ``Litmus.peer_not_away,
      ``Litmus.exposed_run, ``Litmus.tso_framed, ``Litmus.ra_framed] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Tests
