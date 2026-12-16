module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Reservation.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.FirstFault

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso

variable {A : Interface.{0, 0}} {T Q F : Type} {M : Profile A T F}
    {P : Control.Program (Extension.sum x86Interface A) T Q}
    {W : Sail.Futex.Addr → Prop} {allowed : A.Cmd → Prop}

theorem plain_data (sep : Reservation W allowed P) {a b es} (path : Visible.Runs (run M P) a es b)
    {e : XEvent T} (mem : Sum.inl e ∈ es) {x} (covered : RaceUB.Covers e x) : Data W x := by
  obtain ⟨_, _, rfl⟩ := List.append_of_mem mem
  obtain ⟨_, _, _, _, ⟨c, r, issue, step⟩, _⟩ := take_offer path
  cases c with
  | inr _ => exact step.elim
  | inl _ => exact sep.data issue (M.plain step).1 x covered

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Proofs
