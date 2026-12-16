module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Reflect
public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Preserve

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs

open _root_.SSA (Thr St)
open SSA.Pool (tid)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {z : Tick} {u v : Mem}

variable {C : Code X} {x y : RawState X}

private theorem reaches {s t : Pool X × SSA.RAV.Views Nat} {m n : SSA.RAV.Mem Nat}
    (go : SSA.RAV.RPoolReaches (SSA.RAV.mach Nat) s m t n)
    (check : Closed lock m.dom C) (ready : Ready root lock C x)
    (init : Aligned root lock x u ⟨s.1, s.2, m⟩) :
    n.dom = m.dom ∧ ∃ ts y v, Ready root lock C y ∧
      Path root lock x u ⟨s.1, s.2, m⟩ ts y v ⟨t.1, t.2, n⟩ := by
  induction go generalizing x u with
  | refl => exact ⟨rfl, [], x, u, ready, .nil init⟩
  | @step c c' _ m m' _ _ st _ ih =>
    obtain ⟨_, dom, y, v, z, go, ok, turn, align⟩ :=
      reflect_step (d := ⟨c'.1, c'.2, m'⟩) check ready init st
    change m'.dom = m.dom at dom
    obtain ⟨same, ts, f, w, guard, path⟩ := ih (by rw [dom]; exact check) (preserve check ready go ok) align
    exact ⟨same.trans dom, z :: ts, f, w, guard, .cons init go turn path⟩

/-- Every reachable concrete RAV configuration has a raw Sail path. -/
theorem reflect_reach (check : Closed lock c.mem.dom C) (ready : Ready root lock C x)
    (init : Aligned root lock x u c)
    (go : SSA.RAV.RPoolReaches (SSA.RAV.mach Nat) c.control c.mem d.control d.mem) :
    d.mem.dom = c.mem.dom ∧ ∃ ts y v, Ready root lock C y ∧ Path root lock x u c ts y v d := by
  exact reaches go check ready init

/-- Program-wide absence of RAV faults. Sail race freedom follows from ready.guarded. -/
theorem no_faults (check : Closed lock c.mem.dom C) (ready : Ready root lock C x)
    (init : Aligned root lock x u c) :
    ¬ SSA.RAV.RPoolFaults (SSA.RAV.mach Nat) c.control c.mem := by
  rintro ⟨⟨σ, V⟩, m, go, bad⟩
  obtain ⟨dom, ts, y, v, ok, path⟩ := reflect_reach (d := ⟨σ, V, m⟩) check ready init go
  exact safe_at (c := ⟨σ, V, m⟩) (by rw [dom]; exact check) ok (endpoints path).2.1 bad

variable {r : Nat → Config X} {B : Nat → Finset Nat}

/-- Preserve an entire given concrete execution. Choose one raw control stream
and reconstruct the same ticks and byte observations on all three Sail bases. -/
theorem reflect_stream (check : Closed lock (r 0).mem.dom C) (ready : Ready root lock C x)
    (init : Aligned root lock x u (r 0))
    (go : ∀ n, SSA.RAV.RPoolStep (SSA.RAV.mach Nat) (r n).control (r n).mem (B n)
      (r (n + 1)).control (r (n + 1)).mem) :
    ∃ q k m, q 0 = x ∧ m 0 = u ∧ (∀ n, Aligned root lock (q n) (m n) (r n)) ∧
      (∀ n, B n = ∅ ∧ Turn root (r n) (k n) (r (n + 1))) ∧
      (∀ b, RawRuns b root q k u) ∧ (∀ b p, Checked b p root (fun n => annotate lock (q n)) k m) := by
  let I (n : Nat) (a : RawState X × Mem × Tick) :=
    Ready root lock C a.1 ∧ Aligned root lock a.1 a.2.1 (r n) ∧ (r n).mem.dom = (r 0).mem.dom
  let R (n : Nat) (a b : RawState X × Mem × Tick) :=
    (Protocol.schedule (raw root)).Tr a.1 b.2.2 b.1 ∧ Allowed lock (r 0).mem.dom b.2.2 ∧
      B n = ∅ ∧ Turn root (r n) b.2.2 (r (n + 1))
  have grow (n) (a) (h : I n a) : ∃ b, I (n + 1) b ∧ R n a b := by
    obtain ⟨empty, dom, y, v, z, step, ok, turn, align⟩ :=
      reflect_step (by rw [h.2.2]; exact check) h.1 h.2.1 (go n)
    rw [h.2.2] at ok
    exact ⟨(y, v, z), ⟨preserve check h.1 step ok, align, dom.trans h.2.2⟩, step, ok, empty, turn⟩
  obtain ⟨f, first, inv, steps⟩ := chain (I := I) (R := R) (s := (x, u, .env)) ⟨ready, init, rfl⟩ grow
  let q := fun n => (f n).1
  let k := fun n => (f (n + 1)).2.2
  let m := fun n => (f n).2.1
  have eq : m 0 = u := congrArg (fun a => a.2.1) first
  have lifted : Lifted root lock (r 0) q k m :=
    ⟨fun n => (steps n).1, r, rfl, fun n => (inv n).2.1, fun n => (steps n).2.2.2⟩
  have ok : ∀ n, Allowed lock (r 0).mem.dom (k n) := fun n => (steps n).2.1
  exact ⟨q, k, m, congrArg Prod.fst first, eq, fun n => (inv n).2.1, fun n => (steps n).2.2,
    fun b => (raw_stream_iff (inv 0).1.guarded (eq ▸ (inv 0).2.1) ok).mpr ⟨m, eq, lifted⟩,
    fun b p => (stream_iff (inv 0).1.guarded (inv 0).2.1 ok).mpr lifted⟩

variable {q : Nat → RawState X} {k : Nat → Tick} {b : RaceLadder.Model}

/-- No tick restriction is needed for programs that never acknowledge finish. -/
theorem program_iff (check : Closed lock c.mem.dom C) (ready : Ready root lock C (q 0))
    (init : Aligned root lock (q 0) u c)
    (ongoing : ∀ h t, C h t → ¬ SSA.Ended t) :
    RawRuns b root q k u ↔ ∃ m, m 0 = u ∧ Lifted root lock c q k m := by
  have valid (ctl : ∀ n, (Protocol.schedule (raw root)).Tr (q n) (k n) (q (n + 1))) :
      ∀ n, Allowed lock c.mem.dom (k n) := by
    have ok (n : Nat) (h : Ready root lock C (q n)) : Allowed lock c.mem.dom (k n) := by
      rcases allowed_or_finish check h (ctl n) with a | ⟨i, t, node, end', _⟩
      · exact a
      · obtain ⟨_, flag, ht, _⟩ := h.actors i t node
        exact (ongoing flag t ht end').elim
    have invariant (n : Nat) : Ready root lock C (q n) := by
      induction n with
      | zero => exact ready
      | succ n ih => exact preserve check ih (ctl n) (ok n ih)
    exact fun n => ok n (invariant n)
  constructor
  · exact fun go => (raw_stream_iff ready.guarded init (valid go.1)).mp go
  · rintro ⟨m, eq, go⟩
    exact (raw_stream_iff ready.guarded init (valid go.1)).mpr ⟨m, eq, go⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs
