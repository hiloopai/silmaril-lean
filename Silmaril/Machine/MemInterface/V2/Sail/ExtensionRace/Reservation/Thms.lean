module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Reservation.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.Reservation

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Reservation

open V2.X86 Silmaril.X86.MemoryModel.Tso

variable {A : Interface.{0, 0}} {T Q F : Type} {M : Profile A T F}
    {P : Control.Program (Extension.sum x86Interface A) T Q}
    {W : Sail.Futex.Addr → Prop} {allowed : A.Cmd → Prop}

/-- A memory-only client needs no reserved words. -/
theorem memory (C : Control.Program x86Interface T Q) :
    Reservation (fun _ => False) allowed (C.map (Extension.inl x86Interface A)) where
  data _ _ _ _ _ ha := ha.elim
  word h := by obtain ⟨_, eq, _⟩ := h; cases eq

theorem interleave (sep : Reservation W allowed P) : Reservation W allowed P.interleave where
  data h := sep.data h.1
  word h := sep.word h.1

/-- All bytes in an actual plain access are outside every reserved word.
Unrestricted observations after UB need not have this property. -/
theorem plain_data (sep : Reservation W allowed P) {a b es} (path : Visible.Runs (run M P) a es b)
    {e : XEvent T} (mem : Sum.inl e ∈ es) {x} (covered : RaceUB.Covers e x) : Data W x :=
  Proofs.plain_data sep path mem covered

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Reservation
