module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexABI.Refinement

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Proofs

open Control (Program Tick)
open Extension (sum Model)
open Silmaril.X86.MemoryModel.Tso (Mem)

variable {I : Interface.{0, 0}} {T E Q K : Type}

theorem translate_interleave (mode : Mode) (P : Program (sum I interface) T Q) :
    (translate mode P).interleave = translate mode P.interleave := by
  unfold Program.interleave translate
  congr 1
  funext q t c r q'
  cases c with
  | inl => rfl
  | inr =>
    apply propext
    exact ⟨fun ⟨⟨d, v, tr, hp⟩, frame⟩ => ⟨d, v, tr, hp, frame⟩,
      fun ⟨d, v, tr, hp, frame⟩ => ⟨⟨d, v, tr, hp⟩, frame⟩⟩

variable [DecidableEq T] {mode : Mode} {key : Futex.Addr → Option K}
variable {M : Model I T E} {shared : M.State → Mem}
variable {P : Program (sum I interface) T Q} {x y : Q × (M.State × Futex.Slots T)}
variable {z : Tick T (E ⊕ Futex.Event T)} {zs : List (Tick T (E ⊕ Futex.Event T))}

theorem run_step (keys : KeyUnique key) (h : (run M shared mode key P).Tr x z y) :
    (Futex.run M shared (translate mode P)).Tr x z y := by
  obtain ⟨h, gate⟩ := h
  refine ⟨?_, gate⟩
  cases z with
  | silent => exact h
  | env => exact h
  | effect t e =>
    obtain ⟨c, r, hp, hh⟩ := h
    cases c <;> cases e
    · exact ⟨.inl _, r, hp, hh⟩
    · exact False.elim hh
    · exact False.elim hh
    · obtain ⟨d, v, tr, ha⟩ := handler_sound keys hh
      exact ⟨.inr d, v, ⟨_, _, tr, hp⟩, ha⟩

theorem run_finite (keys : KeyUnique key) (h : (run M shared mode key P).MTr x zs y) :
    (Futex.run M shared (translate mode P)).MTr x zs y := by
  induction h with
  | refl => exact .refl
  | stepL h _ ih => exact .stepL (run_step keys h) ih

end Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Proofs
