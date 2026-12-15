module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Defs
import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Thms
import Silmaril.Machine.MemInterface.V2.Sail.Visible.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Proofs

open Silmaril.X86.MemoryModel.Tso
open Futex (Addr Word readWord empty)

private theorem left {a : Addr} {p q r : PC} {c : interface.Cmd} {v : interface.Reply c}
    (h : Call a p c v q) :
    (fragment a).interleave.issue (pcs p r) false c v (pcs q r) := by
  exact ⟨h, fun t ne => by cases t <;> simp_all [pcs]⟩

private theorem right {a : Addr} {p q r : PC} {c : interface.Cmd} {v : interface.Reply c}
    (h : Call a p c v q) :
    (fragment a).interleave.issue (pcs r p) true c v (pcs r q) := by
  exact ⟨h, fun t ne => by cases t <;> simp_all [pcs]⟩

/-- Build the same two-thread schedule using the one-word step theorem of each machine. -/
private theorem assemble (M : Model Bool) (shared : M.base.State → Mem) (a : Addr)
    (ready : M.base.State → Prop)
    (step : ∀ t (c : Cmd) (old : Word) s, c.addr = a → ready s →
      readWord (shared s) a = some old →
      ∃ s', M.extra t c old ⟨t, c, old⟩ s s' ∧ ready s' ∧
        readWord (shared s') a = some (c.next old))
    (s : M.base.State) (ok : ready s) (free : readWord (shared s) a = some 0) :
    ∃ u, Handoff M shared a s u ∧
      ready u ∧ readWord (shared u) a = some 2 := by
  obtain ⟨s₁, fast₁, ok₁, held⟩ := step false (fast a) 0 s rfl ok free
  obtain ⟨s₂, fast₂, ok₂, still⟩ := step true (fast a) 1 s₁ rfl ok₁ held
  obtain ⟨s₃, mark, ok₃, marked⟩ := step true (contend a) 1 s₂ rfl ok₂ still
  obtain ⟨s₄, give, ok₄, again⟩ := step false (unlock a) 2 s₃ rfl ok₃ marked
  obtain ⟨s₅, take, ok₅, done⟩ := step true (contend a) 0 s₄ rfl ok₄ again
  let w := Function.update empty true (.pending a)
  let v := Futex.select w a {true}
  have sel : Futex.Selection w a 1 {true} := by
    refine ⟨?_, by simp, .inl (by simp)⟩
    simp [w]
  have resumed : empty = Function.update v true .idle := by
    funext t; cases t <;> simp [v, w, Futex.select, empty]
  refine ⟨s₅, ?_, ok₅, done⟩
  refine .stepL (s2 := (pcs .held .start, s₁, empty)) ?_ ?_
  · exact ⟨⟨_, _, left (.fast 0), rfl, fast₁, rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .held .slow, s₂, empty)) ?_ ?_
  · exact ⟨⟨_, _, right (.fast 1), rfl, fast₂, rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .held .wait, s₃, empty)) ?_ ?_
  · exact ⟨⟨_, _, right (.slow 1), rfl, mark, rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .held .blocked, s₃, w)) ?_ ?_
  · exact ⟨⟨_, _, right .pending, .wait .., ⟨rfl, marked, rfl⟩, rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .wake .blocked, s₄, w)) ?_ ?_
  · exact ⟨⟨_, _, left (.unlock 2), rfl, give, rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .done .blocked, s₄, v)) ?_ ?_
  · exact ⟨⟨_, _, left (.wake 1), .wake .., ⟨rfl, {true}, sel, rfl, rfl⟩, rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .done .slow, s₄, empty)) ?_ ?_
  · exact ⟨⟨_, _, right .resume, .resume .., ⟨by simp [v, Futex.select], resumed⟩, rfl⟩, trivial⟩
  exact .single _ ⟨⟨_, _, right (.slow 0), rfl, take, rfl⟩, trivial⟩

variable {a : Addr} {m : Mem}

theorem sc_handoff (free : readWord m a = some 0) :
    ∃ u, Handoff (AtomicWord.scModel Bool) id a m u ∧ readWord u a = some 2 := by
  obtain ⟨u, h, _, data⟩ := assemble (AtomicWord.scModel Bool) id a (fun _ => True) (by
    rintro t c old s rfl _ data
    exact ⟨_, sc_iff.mpr ⟨rfl, data, rfl⟩, trivial, read_put ..⟩) m trivial free
  exact ⟨u, h, data⟩

theorem tso_handoff (free : readWord m a = some 0) :
    ∃ u, Handoff (AtomicWord.tsoModel Bool) XState.memory a (xembed m) u ∧
      (∀ t, u.buffer t = []) ∧ readWord u.memory a = some 2 := by
  refine assemble (AtomicWord.tsoModel Bool) XState.memory a (fun s => ∀ t, s.buffer t = [])
    ?_ (xembed m) (fun _ => rfl) free
  rintro t c old s rfl drain data
  exact ⟨{ s with memory := put s.memory c.addr (c.next old) },
    tso_iff.mpr ⟨rfl, drain t, ⟨data, rfl⟩, rfl⟩, drain, read_put ..⟩

theorem ra_handoff (free : readWord m a = some 0) :
    ∃ u, Handoff (AtomicWord.raModel Bool) RA.finalMem a (RA.initial m) u ∧
      Ready a u ∧ readWord (RA.finalMem u) a = some 2 := by
  refine assemble (AtomicWord.raModel Bool) RA.finalMem a (Ready a) ?_ (RA.initial m)
    (ready_initial a m) free
  rintro t c old s rfl ready data
  obtain ⟨u, h, ok⟩ := ra_possible t ready data
  exact ⟨u, h, ok, (ra_update h).after⟩

theorem sc_cannot_erase (free : readWord m a = some 0) :
    ∃ u, Handoff (AtomicWord.scModel Bool) id a m u ∧
      ∀ {Q : Type} (P : Control.Program V2.X86.x86Interface Bool Q) (q q' : Q),
        ¬ Visible.Runs (P.run Control.sc Control.noEnv) (q, m)
          (Extension.expand (fun _ => []) (Visible.events (schedule a))) (q', u) := by
  obtain ⟨u, handoff, held⟩ := sc_handoff free
  refine ⟨u, handoff, ?_⟩
  intro Q P q q' erased
  have run := ((Visible.sc_iff P q q' m u []).mp erased).2
  cases run
  rw [free] at held
  contradiction

end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Proofs
