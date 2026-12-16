module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord.Defs

/-! Recover the visible-word conditions from ordinary and API control offers. -/

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Proofs

open Silmaril.X86.MemoryModel.Tso
open ExtensionRace (Reservation Profile run)

variable {T Q F : Type} {A : Interface.{0, 0}} {words : Sail.Futex.Addr → Prop}

private theorem store_safe {e : XEvent T}
    (h : ∀ x, RaceUB.Covers e x → ExtensionRace.Data words x) : StoreSafe words e := by
  cases e with
  | store => exact fun w hw x hx covered => h x covered w hw hx
  | load | rmw | fence => trivial

public theorem separated_reserved {P : Control.Program (Extension.sum V2.X86.x86Interface Sail.Futex.interface) T Q}
    (sep : ExtensionRace.Futex.Separated words P) : Futex.Reserved words P :=
  ⟨fun issue obs => store_safe (sep.data issue obs), fun issue => sep.word issue⟩

private theorem separated_events {P : Control.Program (Extension.sum V2.X86.x86Interface A) T Q}
    {M : Profile A T F} {allowed : A.Cmd → Prop} {extra : F → Prop}
    (sep : Reservation words allowed P)
    (api : ∀ {t c r f s v}, M.model.extra t c r f s v → allowed c → extra f)
    {x y es} (h : Visible.Runs (run M P) x es y) :
    ∀ e ∈ es, Sum.elim (StoreSafe words) extra e := by
  obtain ⟨zs, path, rfl⟩ := h
  induction path with
  | refl => simp [Visible.events]
  | @stepL x z a _ _ hz _ ih =>
    cases z with
    | silent | env => exact ih
    | effect t e =>
      rw [Visible.events, List.forall_mem_cons]
      refine ⟨?_, ih⟩
      obtain ⟨c, r, issue, call⟩ := hz.1
      rcases c with c | c <;> rcases e with e | e
      · exact store_safe (sep.data issue (M.plain call).1)
      · exact call.elim
      · exact call.elim
      · exact api call (sep.word issue)

variable [DecidableEq T]

public theorem atomic_events {P : Control.Program Sail.AtomicWord.iface T Q}
    (sep : ExtensionRace.AtomicWord.Separated words P) {x y es}
    (h : Visible.Runs (run (ExtensionRace.AtomicWord.profile T .tso) P) x es y) :
    ∀ e ∈ es, AtomicWord.Allowed words e := by
  refine separated_events sep ?_ h
  intro t c r e s v call ok
  rw [call.1]
  exact ok

public theorem joint_events {P : Control.Program Sail.AtomicWord.WithFutex.interface T Q}
    (sep : ExtensionRace.WithFutex.Separated words P) {x y es}
    (h : Visible.Runs (run (ExtensionRace.WithFutex.profile T .tso) P) x es y) :
    ∀ e ∈ es, WithFutex.Allowed words e := by
  refine separated_events sep ?_ h
  intro t c r e s v call ok
  rcases c with c | c <;> rcases e with e | e
  · rw [call.2.1.1]
    exact ok
  · exact call.elim
  · exact call.elim
  · cases call.1 with
    | wait => exact ok
    | wake | resume => trivial

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Proofs
