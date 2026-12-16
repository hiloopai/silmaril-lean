module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Prefixes
import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.RawRuns

/-! Choose the next assignment relative to the preceding one on the
given stream. No compactness argument or independent finite lifts. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (Site Rights Scheduled)
open InfiniteScheduler (RawState Tick raw)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {x y : RawState X} {z : Tick}
  {o r : Rights} {m : Mem} {es : List (Action Nat)}

open InfiniteScheduler (ControlPath Follows RawRuns visible)
variable {b : RaceLadder.Model} {q : Nat → RawState X} {k : Nat → Tick} {v : Nat → Store b}

theorem annotate_stream (fixed : Static (q 0).1) (start : At root (q 0).1 m o)
    (ctrl : ∀ n, (Protocol.schedule (raw root)).Tr (q n) (k n) (q (n + 1)))
    (init : v 0 = origin b m) (exec : Follows (step b) k v) :
    ∃ f : Nat → Rights, f 0 = o ∧ (∀ n, At root (q n).1 (observe b (f n) (v n)) (f n)) ∧
      InfiniteScheduler.Runs .sc root (fun n => label (q n) (f n)) k
        (fun n => observe b (f n) (v n)) := by
  let I n r := Static (q n).1 ∧ At root (q n).1 (observe b r (v n)) r ∧
    Scheduled root (label (q 0) o) (visible k n) (label (q n) r)
  let R n r s := (Protocol.schedule (MixedScheduler.program root)).Tr
    (label (q n) r) (k n) (label (q (n + 1)) s)
  have h0 : I 0 o := ⟨fixed, by rwa [init, observe_initial], [], .refl, rfl⟩
  have cuts n : Execution (step b) (origin b m) (visible k n) (v n) := by
    rw [← init]; exact InfiniteScheduler.memory_prefix exec n
  have grow (n : Nat) (r : Rights) (h : I n r) : ∃ s, I (n + 1) s ∧ R n r s := by
    have st := ctrl n
    have go := exec n
    obtain ⟨t, a, eq⟩ := visible_tick h.1 st
    rw [eq] at st go
    obtain ⟨s, ready, plus, turn⟩ := extend h.2.1 h.2.2 (cuts n) st go
    refine ⟨s, ⟨persistent h.1 (MixedScheduler.effect turn).1, ready, ?_⟩, ?_⟩
    · rw [InfiniteScheduler.visible_next, eq]; exact plus
    · unfold R; rw [eq]; exact turn
  obtain ⟨f, eq, inv, path⟩ := InfiniteScheduler.chain h0 grow
  have ctl : ControlPath root (fun n => label (q n) (f n)) k := path
  refine ⟨f, eq, fun n => (inv n).2.1, ctl, InfiniteScheduler.sc_of_cuts ctl ?_⟩
  intro n
  rw [init, observe_initial]
  exact replay (inv n).2.2 (cuts n)

theorem raw_iff (fixed : Static (q 0).1) (start : At root (q 0).1 m o) :
    RawRuns b root q k m ↔ ∃ (f : Nat → Rights) (u : Nat → Mem), f 0 = o ∧ u 0 = m ∧
      (∀ n, At root (q n).1 (u n) (f n)) ∧
      InfiniteScheduler.Runs .sc root (fun n => label (q n) (f n)) k u := by
  constructor
  · rintro ⟨ctrl, exec⟩
    have runs : ∃ v, v 0 = origin b m ∧ Follows (step b) k v := by cases b <;> exact exec
    obtain ⟨v, init, go⟩ := runs
    obtain ⟨f, eq, inv, run⟩ := annotate_stream fixed start ctrl init go
    exact ⟨f, fun n => observe b (f n) (v n), eq, by dsimp only; rw [init, observe_initial], inv, run⟩
  · rintro ⟨f, u, _, eq, _, run⟩
    exact ⟨fun n => forget (run.1 n),
      (InfiniteScheduler.project run.1).mpr ⟨u, eq, InfiniteScheduler.runs_iff.mpr run⟩⟩

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
