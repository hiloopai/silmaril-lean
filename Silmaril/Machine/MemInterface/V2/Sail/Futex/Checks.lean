module

import Silmaril.Machine.MemInterface.V2.Sail.Futex.Thms

/-!
# Two callers of the extended Sail interface

Thread false stores the word 1 and wakes at most one waiter. Thread true
waits on 0 and reaches the retry point after mismatch or resume. These
schedules test word visibility, independently of any lock protocol.
-/

namespace Silmaril.Machine.MemInterface.V2.Sail.Futex

open V2.X86 Silmaril.X86.MemoryModel.Tso

private def key : Addr := ⟨0, rfl, by decide⟩

example : readWord (writeMem Litmus.zeroMem 0 [1, 2, 3, 4]) key = some 0x04030201 := by decide
example : readWord (entryByte 0 [1, 2, 3]) key = none := by decide

private def bytes : List (BitVec 8) := [1, 0, 0, 0]
private def store : V2.Cmd x86Config :=
  .write 4 0 ⟨writeAcc, 0#64, ()⟩ (fun i => if i.val = 0 then 1 else 0) Fin.elim0

private abbrev I := Extension.sum x86Interface interface
private abbrev PC := Nat × Nat

private inductive Offer : PC → Bool → (c : I.Cmd) → I.Reply c → PC → Prop
  | store (i) : Offer (0, i) false (.inl store) (.ok ()) (1, i)
  | wake (i k : Nat) : Offer (1, i) false (.inr (.wake key 1)) k (2, i)
  | wait (i) : Offer (i, 0) true (.inr (.wait key 0)) WaitResult.pending (i, 1)
  | mismatch (i) : Offer (i, 0) true (.inr (.wait key 0)) WaitResult.mismatch (i, 2)
  | resume (i) : Offer (i, 1) true (.inr .resume) () (i, 2)

private def program : Control.Program I Bool PC := ⟨fun _ _ _ => False, Offer⟩

private abbrev Tick := Control.Tick Bool (XEvent Bool ⊕ Event Bool)
private def put : Tick := .effect false (.inl (.store false 0 bytes))
private def notify (k : Nat) : Tick := .effect false (.inr (.wake false key 1 k))
private def check (r : WaitResult) : Tick := .effect true (.inr (.wait true key 0 r))
private def retry (why : Cause) : Tick := .effect true (.inr (.resume true key why))
private def queued : Slots Bool := Function.update empty true (.pending key)
private def ready : Slots Bool := select queued key {true}

variable {M : Extension.Model x86Interface Bool (XEvent Bool)} {shared : M.State → Mem}
    {s v : M.State}

private theorem put_step {i : Nat} {w : Slots Bool} (idle : w false = .idle)
    (h : M.handle false store (.ok ()) (.store false 0 bytes) s v) :
    (run M shared program).Tr ((0, i), s, w) put ((1, i), v, w) :=
  ⟨⟨.inl store, .ok (), .store i, idle, h, rfl⟩, trivial⟩

private theorem notify_empty :
    (run M shared program).Tr ((1, 0), s, empty) (notify 0) ((2, 0), s, empty) := by
  apply run_extra.mpr
  exact ⟨_, _, .wake 0 0, .wake .., ⟨rfl, ∅, ⟨by simp, by decide, .inr (by simp [empty])⟩,
    rfl, rfl⟩, rfl⟩

private theorem pending {i : Nat} (eq : readWord (shared s) key = some 0) :
    (run M shared program).Tr ((i, 0), s, empty) (check .pending) ((i, 1), s, queued) :=
  run_extra.mpr ⟨_, _, .wait i, .wait .., ⟨rfl, eq, rfl⟩, rfl⟩

private theorem mismatch (eq : readWord (shared s) key = some 1) :
    (run M shared program).Tr ((2, 0), s, empty) (check .mismatch) ((2, 2), s, empty) :=
  run_extra.mpr ⟨_, _, .mismatch 2, .wait .., ⟨rfl, ⟨1, eq, by decide⟩, rfl⟩, rfl⟩

private def updated := writeMem Litmus.zeroMem 0 bytes
private theorem writes :
    Control.sc false store (.ok ()) (.store false 0 bytes) Litmus.zeroMem updated :=
  ⟨.store _ _ rfl _ _, rfl, rfl, rfl⟩

-- Wake before wait. No waiter was found. The changed word prevents blocking.
example : (run (scModel Bool) id program).MTr ((0, 0), Litmus.zeroMem, empty)
    [put, notify 0, check .mismatch] ((2, 2), updated, empty) :=
  .stepL (put_step rfl writes) (.stepL notify_empty (.stepL (mismatch rfl) .refl))

-- Registration before wake. The writer can advance while the waiter is blocked.
private theorem notify_one :
    (run M shared program).Tr ((1, 1), s, queued) (notify 1) ((2, 1), s, ready) :=
  run_extra.mpr ⟨_, _, .wake 1 1, .wake ..,
    ⟨rfl, {true}, ⟨by simp [queued], le_rfl, .inl rfl⟩, rfl, rfl⟩, rfl⟩

private theorem woken :
    (run M shared program).Tr ((2, 1), s, ready) (retry .woken) ((2, 2), s, empty) :=
  run_extra.mpr ⟨_, _, .resume 2, .resume .., ⟨rfl, by funext t; cases t <;> rfl⟩, rfl⟩

example : (run (scModel Bool) id program).MTr ((0, 0), Litmus.zeroMem, empty)
    [check .pending, put, notify 1, retry .woken] ((2, 2), updated, empty) :=
  .stepL (pending rfl) (.stepL (put_step rfl writes) (.stepL notify_one (.stepL woken .refl)))

private theorem spurious :
    (run M shared program).Tr ((0, 1), s, queued) (retry .spurious) ((0, 2), s, empty) :=
  run_extra.mpr ⟨_, _, .resume 0, .resume .., ⟨rfl, by funext t; cases t <;> rfl⟩, rfl⟩

-- Spurious return reaches the same retry point without any wake or memory change.
example : (run (scModel Bool) id program).MTr ((0, 0), Litmus.zeroMem, empty)
    [check .pending, retry .spurious] ((0, 2), Litmus.zeroMem, empty) :=
  .stepL (pending rfl) (.stepL spurious .refl)

private def buffered := enqueue Litmus.xinitial false 0 bytes
private theorem buffers :
    Control.tso false store (.ok ()) (.store false 0 bytes) Litmus.xinitial buffered :=
  ⟨.store _ _ rfl _ _, rfl, rfl, _, _, .refl, .store .., .refl⟩

-- A pending store is visible to its issuer via forwarding. Wake need not drain it.
example : readWord (viewMem buffered false) key = some 1 := by decide
example : (run (tsoModel Bool) XState.memory program).MTr ((0, 0), Litmus.xinitial, empty)
    [put, notify 0, check .pending] ((2, 1), buffered, queued) :=
  .stepL (put_step rfl buffers) (.stepL notify_empty (.stepL (pending rfl) .refl))

-- Committing before wake rules out that blocking outcome.
private def committed : XState Bool := ⟨updated, Function.update buffered.buffer false []⟩

private theorem commit :
    (run (tsoModel Bool) XState.memory program).Tr ((1, 0), buffered, empty)
      .env ((1, 0), committed, empty) :=
  ⟨⟨rfl, .head buffered false 0 bytes [] rfl, rfl⟩, trivial⟩

example : (run (tsoModel Bool) XState.memory program).MTr ((0, 0), Litmus.xinitial, empty)
    [put, .env, notify 0, check .mismatch] ((2, 2), committed, empty) :=
  .stepL (put_step rfl buffers) (.stepL commit (.stepL notify_empty (.stepL (mismatch rfl) .refl)))

private def released := RA.store (RA.initial Litmus.zeroMem) false 0 bytes 1
private theorem releases :
    RA.handler false store (.ok ()) (.store false 0 bytes) (RA.initial Litmus.zeroMem) released :=
  ⟨.store _ _ rfl _ _, .store _ _ _ _ 1 (by decide) rfl (fun _ _ => Nat.zero_lt_succ 0)⟩

-- The comparison sees the latest release, although the waiter's view is still stale.
example : readWord (RA.atView released (released.view true)) key = some 0 := by decide
example : (run (raModel Bool) RA.finalMem program).MTr ((0, 0), RA.initial Litmus.zeroMem, empty)
    [put, notify 0, check .mismatch] ((2, 2), released, empty) :=
  .stepL (put_step rfl releases) (.stepL notify_empty (.stepL (mismatch rfl) .refl))

-- The gate also covers an uncooperative control graph.
example {Q : Type} (p : Control.Program I Bool Q) (q q' : Q) (m : Mem) :
    ¬ (run (scModel Bool) id p).Tr (q, m, queued) (.silent true) (q', m, queued) :=
  blocked_silent (by simp [enabled, queued])

example {Q : Type} (p : Control.Program I Bool Q) (q q' : Q) (m : Mem) :
    ¬ (run (scModel Bool) id p).Tr (q, m, ready)
      (.effect true (.inl (.fence true))) (q', m, ready) := by
  intro h
  obtain ⟨_, _, impossible⟩ := blocked_effect (by simp [enabled, ready, select]) h
  cases impossible

-- A smaller bound can miss an individual waiter. Zero selects nobody.
private def two : Slots Nat := fun i => if i < 2 then .pending key else .idle

example : Step updated two (.wake 2 key 1 1) (select two key {1}) ∧
    select two key {1} 0 = .pending key :=
  ⟨⟨rfl, {1}, ⟨by simp [two], le_rfl, .inl rfl⟩, rfl, rfl⟩, rfl⟩

example : Step updated two (.wake 2 key 0 0) two :=
  ⟨rfl, ∅, ⟨by simp, le_rfl, .inl rfl⟩, rfl, rfl⟩

-- Restriction acts on the concrete SC-to-TSO simulation, keeping joint state.
example (s : Mem × Slots Bool) :
    ((forget x86Interface Bool (XEvent Bool)).map (scToTso Bool)).fn s =
      (xembed s.1, s.2) := rfl

example (p : Control.Program x86Interface Bool PC) (q q' : PC)
    (s v : XState Bool) (es : List (XEvent Bool)) :
    Visible.Runs (run (tsoModel Bool) XState.memory (p.map (Extension.inl _ interface)))
      (q, s, empty) (es.map Sum.inl) (q', v, empty) ↔
        Visible.Runs (p.run Control.tso XFlush) (q, s) es (q', v) :=
  memory_visible (tsoModel Bool) XState.memory p (q, s) (q', v) es

example (m : StepCat.StepModel I) (p : Free.FreeI x86Interface Unit) (s : m.State) :
    Supported.run ((forgetStep x86Interface).obj m) p s =
      Supported.run m (Supported.translate (Extension.inl x86Interface interface) p) s :=
  Extension.run_translate m p s

end Silmaril.Machine.MemInterface.V2.Sail.Futex
