module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Defs

/-! # Comparing the forgotten joint state with the original memory handlers -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace

open Control V2.X86 Silmaril.X86.MemoryModel.Tso CategoryTheory

variable {A : Interface.{0, 0}} {T F : Type} [DecidableEq T]

/-- Exactly the handlers and environments used by `RaceLadder.Runs`. -/
def core (b : RaceLadder.Model) : Extension.Model x86Interface T (XEvent T) :=
  match b with
  | .sc => ⟨Mem, sc, noEnv⟩
  | .tso => ⟨XState T, tso, XFlush⟩
  | .ra => ⟨RA.State T, RA.handler, RA.noEnv⟩

def start (b : RaceLadder.Model) (m : Mem) : (core (T := T) b).State :=
  match b with
  | .sc => m
  | .tso => xembed m
  | .ra => RA.initial m

def finish (b : RaceLadder.Model) : (core (T := T) b).State → Mem → Prop :=
  match b with
  | .sc => Eq
  | .tso => fun s u => s = xembed u
  | .ra => fun s u => RA.finalMem s = u

/-- Arrows to and from the forgotten model. Only the lifted states must
enable every thread. There is no simulation assumption on extra requests. -/
structure MemoryMaps (M : Profile A T F) (b : RaceLadder.Model) where
  lift : core b ⟶ M.model.base
  proj : M.model.base ⟶ core b
  lift_start : ∀ m, lift.fn (start b m) = M.initial m
  proj_start : ∀ m, proj.fn (M.initial m) = start b m
  ready : ∀ t s, M.enabled t (lift.fn s)
  lift_finish : ∀ s u, finish b s u → M.final (lift.fn s) u
  proj_finish : ∀ s u, M.final s u → finish b (proj.fn s) u

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace
