module

import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Thms

/-! # Public clients of the Sail adapter for Neel Krishnaswami's *ssa-v2*
See `NOTICES/KrishnaswamiSSA`. -/

open Silmaril.Machine.MemInterface.V2.Sail
open MixedScheduler
open SSA SSA.Ref SSA.SepAlg
open Silmaril.SSA.SeparationInstitution
open Silmaril.X86.MemoryModel.Tso (Mem)
open scoped SSA.ProdAlg

noncomputable section
variable {T : Std.sig.Ty} {L : CAssn (Std.thr Nat) [T]} {U : CAssn (Std.thr Nat) []}
  {φ : Fx} {r : CTm (Std.thr Nat) [] (.arr T) .reg}
  {E : CEffAlg (Std.thr Nat)} {Ax : CAx (Std.thr Nat)} {ε : E.E []}
  {h g w : SSA.Heap Nat} {root : Nat} {m : RAModelBridge.Memory Nat}
  {u v : Mem} {es : List (RaceUB.Action Nat)} {b : RaceLadder.Model} {p : RaceUB.Policy}
  {o : Rights} {y : RaceUB.Protocol.World Nat} {z : MixedScheduler.State ((Std.model Nat).ty T)}

-- Direct derivations admit nonempty histories and a frame invisible to the main thread.
example (der : CDerOn (Std.specs Nat) E Ax CRule.NoEqEffect (.reg .part (.arr T L φ) r U ε))
    (wf : m.WF) (join : Join h g m.heap) (visible : RAModelBridge.Sees m (.inl root) h)
    (pre : h ∈ ReleaseAcquire.entry (U.sat PUnit.unit))
    (eq : SchedulerRA.agrees u m.heap)
    (ch : Checked b p root ((site (RAModelBridge.startAt root (r.den PUnit.unit) m), o), y) z u es v) :
    ∃ B d, Path root (RAModelBridge.startAt root (r.den PUnit.unit) m) es B d ∧
      site d = z.1.1 ∧ SchedulerRA.agrees v d.mem.heap ∧ ¬ RAModelBridge.Faults root d := by
  have safe := RAModelBridge.typed_correct der wf join visible pre
  obtain ⟨B, d, path, ctrl, heap, _, ok, _⟩ := checked_prefix ch rfl safe eq
  exact ⟨B, d, path, ctrl, heap, ok⟩

-- An institutional partial contract transports the framed post at an observed exit.
example (valid : Concurrent.Region .part (.arr T L φ) r U)
    (pre : h ∈ ReleaseAcquire.entry (U.sat PUnit.unit)) (join : Join h g w)
    (eq : SchedulerRA.agrees u w)
    (ch : Checked b p root ((site (RAModelBridge.start root (r.den PUnit.unit) w), o), y) z u es v)
    {x : (Std.model Nat).ty T} (done : z.1.1.pool.Done x) :
    ∃ (B D : Finset Nat) (x' : (Std.model Nat).ty T) (f h' w' : SSA.Heap Nat),
      SchedulerRA.agrees v f ∧ Nom.Res.mk B (x, f) = Nom.Res.mk D (x', w') ∧
      Disjoint D (Nom.supp g) ∧ Join h' g w' ∧ (x', h') ∈ Machine.plus (exitPost L (Obs.obs ⊤ ∅)) := by
  have safe := (ReleaseAcquire.closed_partial valid).initial root pre join
  obtain ⟨B, d, _, _, heap, _, D, a, f, t, renamed, fresh, _, hj, post⟩ :=
    exit_post ch rfl safe eq done
  exact ⟨B, D, a, d.mem.heap, f, t, heap, renamed, fresh, hj, post⟩

-- Totality gives a genuine scheduler continuation after the word.
example (valid : Concurrent.Region .tot (.arr T ((obsA (Std.thr Nat) [T] ⊤ ∅).star L) φ) r U)
    (pre : h ∈ ReleaseAcquire.entry (U.sat PUnit.unit)) (join : Join h g w)
    (eq : SchedulerRA.agrees u w)
    (ch : Checked b p root ((site (RAModelBridge.start root (r.den PUnit.unit) w), o), y) z u es v) :
    ∃ f B x t, SchedulerRA.agrees v f ∧ (Std.model Nat).Mt.withSched.Exits (SSA.run z.1.1.pool) f B x t := by
  have total := (ReleaseAcquire.closed_total valid).initial root pre join
  obtain ⟨_, d, _, ctrl, heap, _, B, x, t, _, ex⟩ := completion ch rfl total eq
  rw [← ctrl]
  exact ⟨d.mem.heap, B, x, t.mem.heap, heap, ex⟩

-- Select either lock order, and specialize to the existing synchronized Sail RA machine.
example (first : Bool) :
    ∃ k j c z, RAModelBridge.Step 0 lockStart {1} c ∧
      RaceUB.Protocol.RARuns (program 0) ((site c, deposit k), parent) z zeroByte (word k j first) oneByte := by
  obtain ⟨k, j, z, _, c, _, _, alloc, _, ch, _⟩ := locking_runs first
  exact ⟨k, j, c, z, alloc, ((ch .ra .conflict).resolve_left race_free).2⟩

example : (Std.model Nat).Mt.withSched.Blocked (SSA.run (probeStart false).pool) SSA.Heap.empty := by
  obtain ⟨_, _, _, _, _, _, _, blocked⟩ := bad_lock false
  exact blocked

example : RAModelBridge.out 0 (probeStart true) = none := by
  obtain ⟨_, _, _, _, _, _, _, fault, _⟩ := bad_lock true
  exact fault

-- The child's write happens before the parent's read through exactly the release/acquire pair.
example (k j : Nat) :
    RaceUB.HB (.store j 1 [1]) [.sync j (.release k), .sync 0 (.acquire k)] (.load 0 1 [1]) :=
  overlap_hb (x := 1) (pre := [.sync 0 (.spawn j), .sync j (.acquire k)])
    (tail := [.sync 0 (.release k), .sync j .finish, .sync 0 (.join j)])
    (word_permissions k j true) (by simp [RaceUB.Covers, RaceUB.span]) (by simp [RaceUB.Covers, RaceUB.span])
