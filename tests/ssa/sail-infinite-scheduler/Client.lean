module

import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Thms

/-! Public clients for Neel Krishnaswami's pinned scheduler.
See `NOTICES/KrishnaswamiSSA`. -/

open Silmaril.Machine.MemInterface.V2.Sail
open InfiniteScheduler
open SSA SSA.Ref SSA.SepAlg
open Silmaril.SSA.SeparationInstitution
open Silmaril.X86.MemoryModel.Tso (Mem)
open scoped SSA.ProdAlg

noncomputable section

-- Actual program-wide safety, without a permission field on the graph.
example (a : Nat) (p : RaceUB.Policy) (m : Mem) :
    ¬ RaceUB.Fault (RaceUB.Protocol.schedule (raw 0)) id p RaceUB.Protocol.RAStep
      (MixedScheduler.site (allocated a), MixedScheduler.parent)
      (RaceUB.Protocol.RAState.embed (RA.initial m)) :=
  prog2_drf a _ p _ _

example (b : RaceLadder.Model) (q : Nat → RawState (SSA.Val Nat)) (k : Nat → InfiniteScheduler.Tick)
    (start : (q 0).1 = MixedScheduler.site (allocated 1)) :
    ¬ RawRuns b 0 q k (SchedulerRA.single 1 0) :=
  prog2_no_infinite (by decide) start

-- One real RA history with infinitely many distinct writes, even though the byte never changes.
example : ∃ s : Nat → RaceUB.Protocol.RAState Nat,
    s 0 = RaceUB.Protocol.RAState.embed (RA.initial (SchedulerRA.single 1 1)) ∧
    Follows RaceUB.Protocol.RAStep alternating s ∧
    ∃ stamp : Nat → Nat, Function.Injective stamp ∧
      ∀ r, (s (3*r + 1)).bytes.history (stamp r) = none ∧
        (s (3*r + 2)).bytes.history (stamp r) ≠ none := by
  obtain ⟨_, _, _, _, _, runs, _⟩ := workers_run
  obtain ⟨s, init, steps⟩ := (runs .ra).2
  obtain ⟨stamp, injective, written⟩ := workers_stamps steps
  refine ⟨s, init, steps, stamp, injective, ?_⟩
  intro r
  obtain ⟨msg, _, fresh, keep⟩ := written r
  exact ⟨fresh, by rw [keep _ (by omega)]; exact Option.some_ne_none _⟩

example : (SSA.Std.model Nat).Mt.withSched.Diverges (SSA.run workers.pool) workers.mem.heap := by
  obtain ⟨_, _, _, _, _, _, _, _, _, pinned⟩ := workers_run
  exact pinned

example (m : Mem) (p : RaceUB.Policy) :
    ¬ RaceUB.Fault (RaceUB.Protocol.schedule (raw 0)) id p RaceUB.Protocol.step start m :=
  program_drf workers_protected _ p m

-- The two CSL entry points apply to actual uninstrumented streams once the syntax is checked.
variable {T : Std.sig.Ty} {L : CAssn (Std.thr Nat) [T]} {U : CAssn (Std.thr Nat) []}
  {φ : Fx} {r : CTm (Std.thr Nat) [] (.arr T) .reg}
  {E : CEffAlg (Std.thr Nat)} {Ax : CAx (Std.thr Nat)} {ε : E.E []}
  {h g w : SSA.Heap Nat} {root lock : Nat} {m : RAModelBridge.Memory Nat} {u : Mem}
  {b : RaceLadder.Model} {q : Nat → RawState ((Std.model Nat).ty T)} {k : Nat → InfiniteScheduler.Tick}

example (der : CDerOn (Std.specs Nat) E Ax CRule.NoEqEffect (.reg .part (.arr T L φ) r U ε))
    (wf : m.WF) (join : Join h g m.heap) (vis : RAModelBridge.Sees m (.inl root) h)
    (pre : h ∈ ReleaseAcquire.entry (U.sat PUnit.unit))
    (init : MixedScheduler.site (RAModelBridge.startAt root (r.den PUnit.unit) m) = (q 0).1)
    (eq : SchedulerRA.agrees u m.heap) (check : Invariant root lock (q 0)) (run : RawRuns b root q k u) :
    ∃ out, RAModelBridge.out root (RAModelBridge.startAt root (r.den PUnit.unit) m) = some out ∧ none ∈ out := by
  obtain ⟨_, heap, sc⟩ := (raw_iff check).mp run
  have hc := RAModelBridge.typed_correct der wf join vis pre
  obtain ⟨_, _, _, _, _, _, out, hr, _, hd⟩ :=
    correct_diverges hc (q := fun n => annotate lock (q n)) init (heap ▸ eq)
      ((checked_iff (b := b) (p := .conflict)).mpr sc)
  exact ⟨out, hr, hd⟩

example (valid : Concurrent.Region .tot (.arr T ((obsA (Std.thr Nat) [T] ⊤ ∅).star L) φ) r U)
    (pre : h ∈ ReleaseAcquire.entry (U.sat PUnit.unit)) (join : Join h g w)
    (init : MixedScheduler.site (RAModelBridge.start root (r.den PUnit.unit) w) = (q 0).1)
    (eq : SchedulerRA.agrees u w) (check : Invariant root lock (q 0)) : ¬ RawRuns b root q k u := by
  intro run
  obtain ⟨_, heap, sc⟩ := (raw_iff check).mp run
  have total := (ReleaseAcquire.closed_total valid).initial root pre join
  exact total_excludes total (q := fun n => annotate lock (q n)) init (heap ▸ eq)
    ((checked_iff (b := b) (p := .conflict)).mpr sc)
