module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Buffers
import Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation.Thms

/-! # Lift SC loops and transport drained TSO executions through the numbered FIFO simulation -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Proofs

open Silmaril.X86.MemoryModel.Tso V2.X86 RA.Simulation

variable {T : Type} [DecidableEq T] {R : Region} {t : T} {c : Bulk.Call}

private theorem embed {cmd : x86Interface.Cmd} {r : x86Interface.Reply cmd}
    {e : XEvent T} {h u : Mem} (act : Control.sc t cmd r e h u) :
    Control.tso t cmd r e (xembed h) (xembed u) :=
  ⟨act.1, Bridge.sc_to_tso_handler t cmd h u r act.2⟩

theorem of_sc {h u : Mem} (sc : Bulk.SC.execution t c h u) :
    TsoRun R t c (xembed h) (xembed u) := by
  let step := iteration Control.tso (Gap Control.tso XFlush R t) t c
  have one : ∀ i a b, Bulk.SC.iteration t c.dst c.op i a b → step i (xembed a) (xembed b) := by
    rintro i a b ⟨v, rd, wr⟩
    refine ⟨xembed a, v, xembed a, xembed a, .refl, ?_, .refl, embed wr⟩
    cases e : c.op <;> simp only [e, Bulk.Op.source] at rd ⊢
    · exact ⟨rd, trivial⟩
    · exact embed rd
    · exact embed rd
  let back := (c.op.input some).backward c.dst
  suffices ∀ n k b, Bulk.Chain (Bulk.SC.iteration t c.dst c.op) back k n h b →
      Bulk.Chain step back k n (xembed h) (xembed b) from ⟨_, this _ _ _ sc, .refl⟩
  intro n
  induction n with
  | zero => rintro _ _ rfl; rfl
  | succ n ih =>
    rintro k b ⟨a, prev, last⟩
    exact ⟨_, ih _ _ prev, one _ _ _ last⟩

variable {s u : XState T}

omit [DecidableEq T] in
private theorem weaken {p q : RA.State T → RA.State T → Prop} (h : Move s u p)
    (f : ∀ x y, p x y → q x y) : Move s u q :=
  compose h stutter (by rintro x y _ hp rfl; exact f x y hp)

private theorem action {cmd : x86Interface.Cmd} {r : x86Interface.Reply cmd}
    {e : XEvent T} (act : Control.tso t cmd r e s u) : Move s u (RA.handler t cmd r e) := by
  refine weaken (ordinary (weak act) ?_) (fun _ _ h => ⟨act.1, h⟩)
  cases act.1 <;> simp

private theorem gap (h : Gap Control.tso XFlush R t s u) :
    Move s u (Gap RA.handler RA.noEnv R t) := by
  induction h with
  | refl => exact weaken stutter (by rintro _ _ rfl; exact .refl)
  | tail _ h ih =>
    rcases h with fl | ⟨j, cmd, r, e, ne, away, act⟩
    · exact compose ih (RA.Simulation.flush fl) (by rintro _ _ _ prev rfl; exact prev)
    · exact compose ih (action act)
        (fun _ _ _ prev next => prev.tail (.inr ⟨j, cmd, r, e, ne, away, next⟩))

private abbrev thenDo (p q : RA.State T → RA.State T → Prop) :=
  fun x z => ∃ y, p x y ∧ q y z

omit [DecidableEq T] in
private theorem serial {v : XState T} {p q : RA.State T → RA.State T → Prop}
    (a : Move s v p) (b : Move v u q) : Move s u (thenDo p q) :=
  compose a b (fun _ y _ h g => ⟨y, h, g⟩)

private theorem byte_move {i : Nat}
    (step : iteration Control.tso (Gap Control.tso XFlush R t) t c i s u) :
    Move s u (iteration RA.handler (Gap RA.handler RA.noEnv R t) t c i) := by
  obtain ⟨a, b, v, w, before, rd, between, wr⟩ := step
  have last := serial (gap between) (action wr)
  cases e : c.op.source <;> simp only [e] at rd
  · obtain ⟨value, rfl⟩ := rd
    refine compose (gap before) last ?_
    rintro x y z first ⟨m, mid, store⟩
    exact ⟨y, b, y, m, first, by rw [e]; exact ⟨value, rfl⟩, mid, store⟩
  · refine compose (serial (gap before) (action rd)) last ?_
    rintro x y z ⟨l, first, load⟩ ⟨m, mid, store⟩
    exact ⟨l, b, y, m, first, by rw [e]; exact load, mid, store⟩

private theorem move (run : TsoRun R t c s u) : Move s u (RaRun R t c) := by
  let back := (c.op.input some).backward c.dst
  let tso := iteration Control.tso (Gap Control.tso XFlush R t) t c
  let ra := iteration RA.handler (Gap RA.handler RA.noEnv R t) t c
  have loop : ∀ n k v, Bulk.Chain tso back k n s v → Move s v (Bulk.Chain ra back k n) := by
    intro n
    induction n with
    | zero => rintro _ _ rfl; exact stutter
    | succ n ih =>
      rintro k v ⟨w, before, last⟩
      exact serial (ih _ _ before) (byte_move last)
  obtain ⟨v, steps, after⟩ := run
  exact serial (loop _ _ _ steps) (gap after)

theorem of_tso {h : Mem} (run : TsoRun R t c (xembed h) u) (empty : ∀ j, u.buffer j = []) :
    ∃ r, RaRun R t c (RA.initial h) r ∧ RA.finalMem r = u.memory := by
  obtain ⟨k, back⟩ := move run 0
  have fit := empty_fit empty k
  obtain ⟨_, start, sim⟩ := back _ fit
  obtain ⟨r, _, matched, _, steps⟩ := sim _ _ (initial_match start)
  exact ⟨r, steps, drained_match fit matched empty⟩

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Proofs
