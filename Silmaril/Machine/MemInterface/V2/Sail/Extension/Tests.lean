module

import Silmaril.Machine.MemInterface.V2.Sail.Extension.Thms
import Silmaril.Machine.MemInterface.V2.Sail.RA.Defs
import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Protocol.Defs
import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Thms

namespace Silmaril.Machine.MemInterface.V2.Sail.Extension

open CategoryTheory Control V2.X86 Silmaril.X86.MemoryModel.Tso

-- The existing synchronization protocol uses exactly this command sum.
example (T : Type) :
    inl x86Interface ⟨RaceUB.Sync T, fun _ => Unit⟩ = RaceUB.Protocol.includeMem T := rfl

private def api : Interface := ⟨Unit, fun _ => Unit⟩
private def bytes : Model x86Interface Bool (XEvent Bool) := ⟨Mem, sc, noEnv⟩

-- The extra request writes byte 1 at address 0 and sets a private flag.
private def put : Extended x86Interface api Bool (XEvent Bool) Unit where
  base := frame bytes Bool
  extra _ _ _ _ s u := u = (writeMem s.1 0 [1], true)

-- Both fault policies agree with embedded SC on the fault-free fragment,
-- despite the fact that the added operation could change memory.
example {Q : Type} (P : Program x86Interface Bool Q) (p : RaceUB.Policy)
    (q q' : Q) (m u : Mem) (es : List (XEvent Bool))
    (safe : ¬ RaceUB.Fault P.schedule RaceUB.Action.mem p SCStep q m) :
    Visible.Runs ((P.map (inl x86Interface api)).run put.handle put.base.env)
      (q, m, false) (es.map Sum.inl) (q', u, false) ↔ RaceUB.Runs p P q q' m es u :=
  (memory_visible put P ..).trans ((frame_visible bytes false P (q, m) es (q', u)).trans
    (RaceUB.runs_iff_of_no_fault safe).symm)

private def call : Program (sum x86Interface api) Bool Unit :=
  ⟨fun _ _ _ => False, fun _ _ c _ _ => c = .inr ()⟩

private def written : Mem := writeMem Litmus.zeroMem 0 [1]

-- Exact restriction does not imply mixed-run erasure. With SC there is no
-- empty-word path between these two projected memories.
example : Visible.Runs (call.run put.handle put.base.env)
    ((), Litmus.zeroMem, false) [.inr ()] ((), written, true) :=
  ⟨[.effect false (.inr ())], .single _ ⟨.inr (), (), rfl, rfl⟩, rfl⟩

example : ¬ Visible.Runs ((hide call).run sc noEnv)
    ((), Litmus.zeroMem) (expand (fun _ => []) [Sum.inr ()]) ((), written) := by
  intro h
  have hm : Execution (SCStep (Tid := Bool)) Litmus.zeroMem [] written :=
    ((Visible.sc_iff ..).mp h).2
  generalize eq : written = u at hm
  cases hm
  have := congrArg (fun m : Mem => m 0) eq
  contradiction

-- TSO does allow an empty visible word to commit pending stores.
private def fifo : Model x86Interface Bool (XEvent Bool) := ⟨XState Bool, tso, XFlush⟩

private def flush : Extended x86Interface api Bool (XEvent Bool) Unit where
  base := fifo
  extra _ _ _ _ s u := XFlushes s u

example {s u : XState Bool} (h : XFlush s u) :
    Visible.Runs ((hide call).run tso XFlush) ((), s) [] ((), u) := by
  have run : Visible.Runs (call.run flush.handle flush.base.env) ((), s) [.inr ()] ((), u) :=
    ⟨[.effect false (.inr ())], .single _ ⟨.inr (), (), rfl, .single h⟩, rfl⟩
  exact erase_visible flush call (𝟙 fifo) (fun k => k) run

-- A request that performs an RA fence expands to a visible fence. The
-- target keeps the updated views and trace, even on repeated calls.
private def ordered : Extended x86Interface api Bool (XEvent Bool) Bool where
  base := ⟨RA.State Bool, RA.handler, RA.noEnv⟩
  extra t _ _ f s u := t = f ∧ u = RA.fence s t

private def barriers : Program x86Interface Bool Unit :=
  ⟨fun _ _ _ => False, fun _ _ c _ _ => c = (Cmd.barrier .mfence : Cmd x86Config)⟩

example {x y : Unit × RA.State Bool} {es : List (XEvent Bool ⊕ Bool)}
    (h : Visible.Runs (call.run ordered.handle ordered.base.env) x es y) :
    Visible.Runs (barriers.run RA.handler RA.noEnv) x (expand (fun t => [.fence t]) es) y := by
  refine (project_iff (call.run ordered.handle ordered.base.env)
    (barriers.run RA.handler RA.noEnv) id (fun t => [.fence t])).mp ?_ x es y h
  rintro ⟨q, s⟩ z ⟨q', u⟩ hz
  cases z with
  | silent _ => exact hz.1.elim
  | env => exact hz.2.elim
  | effect t e =>
    obtain ⟨c, r, hi, hh⟩ := hz
    change c = Sum.inr () at hi
    subst c
    cases e with
    | inl _ => exact hh.elim
    | inr f =>
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨[.effect t (.fence t)], .single _ ⟨.barrier .mfence, (), rfl, .fence, .fence s t⟩,
        rfl⟩

-- Hiding synchronization before checking plain writes changes the verdict.
private def handoff : List (XEvent Bool ⊕ (Bool × RaceUB.Sync Bool)) :=
  [.inr (false, .acquire 0), .inl (.store false 0 [1]), .inr (false, .release 0),
   .inr (true, .acquire 0), .inl (.store true 0 [2]), .inr (true, .release 0)]

example :
    RaceUB.clean .writesOnly []
      (handoff.map (Sum.elim RaceUB.Action.mem fun a => .sync a.1 a.2)) = true ∧
    RaceUB.clean .writesOnly []
      ((expand (fun _ => []) handoff).map RaceUB.Action.mem) = false := by decide

end Silmaril.Machine.MemInterface.V2.Sail.Extension
