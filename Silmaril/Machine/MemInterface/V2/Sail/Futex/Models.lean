module

public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RA.Defs

/-!
# Futexes on the Sail control handlers

The base model of the extension has joint state. Its memory operations
obey the original handler whenever the issuer has no outstanding wait.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Futex

open CategoryTheory V2.X86 Silmaril.X86.MemoryModel.Tso

variable {I : Interface.{0, 0}} {T E S Q : Type}

/-- Restrict objects and simulations to the original command vocabulary. -/
abbrev forget (I : Interface.{0, 0}) (T E : Type) :
    Extension.Extended I interface T E (Event T) ⥤ Extension.Model I T E :=
  Extension.forget I interface T E (Event T)

/-- Restriction for total step implementations of the combined vocabulary. -/
abbrev forgetStep (I : Interface.{0, 0}) :
    StepCat.StepModel (Extension.sum I interface) ⥤ StepCat.StepModel I :=
  Extension.forgetStep I interface

/-- Restriction for monadic implementations of the combined vocabulary. -/
abbrev forgetImpl (I : Interface.{0, 0}) :
    MonadImpl.MonadImpl (Extension.sum I interface) ⥤ MonadImpl.MonadImpl I :=
  Extension.forgetImpl I interface

/-- Applies to both successful memory replies and offers checked for races. -/
def enabled (t : T) (s : S × Slots T) : Prop := s.2 t = .idle

/-- A non-futex request may advance only an idle caller. Independent
environment steps, such as FIFO commits, never require an idle caller. -/
def extend [DecidableEq T] (M : Extension.Model I T E) (shared : M.State → Mem) :
    Extension.Extended I interface T E (Event T) where
  base.State := M.State × Slots T
  base.handle t c r e s u := enabled t s ∧
    (Extension.frame M (Slots T)).handle t c r e s u
  base.env := (Extension.frame M (Slots T)).env
  extra := handler shared

/-- A simulation back to the actual memory handler from any slot state. -/
def project [DecidableEq T] (M : Extension.Model I T E) (shared : M.State → Mem) :
    (forget I T E).obj (extend M shared) ⟶ M where
  fn := Prod.fst
  handles h := h.2.1
  steps h := h.1

/-- The reverse simulation initializes every slot to idle. -/
def embed [DecidableEq T] (M : Extension.Model I T E) (shared : M.State → Mem) :
    M ⟶ (forget I T E).obj (extend M shared) where
  fn s := (s, empty)
  handles h := ⟨rfl, h, rfl⟩
  steps h := ⟨h, rfl⟩

/-- Use the Sail scheduler, additionally suspending silent local computation
while the thread awaits resume. With interleaved control, other threads
cannot advance this thread's program counter. -/
def run [DecidableEq T] (M : Extension.Model I T E) (shared : M.State → Mem)
    (P : Control.Program (Extension.sum I interface) T Q) :
    Cslib.LTS (Q × (M.State × Slots T)) (Control.Tick T (E ⊕ Event T)) where
  Tr x z y :=
    (P.run (extend M shared).handle (extend M shared).base.env).Tr x z y ∧
    match z with
    | .silent t => enabled t x.2
    | _ => True

abbrev scModel (T : Type) : Extension.Model x86Interface T (XEvent T) :=
  ⟨Mem, Control.sc, Control.noEnv⟩

abbrev tsoModel (T : Type) [DecidableEq T] : Extension.Model x86Interface T (XEvent T) :=
  ⟨XState T, Control.tso, XFlush⟩

abbrev raModel (T : Type) [DecidableEq T] : Extension.Model x86Interface T (XEvent T) :=
  ⟨RA.State T, RA.handler, RA.noEnv⟩

/-- Compare in shared SC memory. -/
def sc (T : Type) [DecidableEq T] := extend (scModel T) id

/-- Compare committed memory, without store forwarding or implicit flushes. -/
def tso (T : Type) [DecidableEq T] := extend (tsoModel T) XState.memory

/-- Compare at the per-byte modification-order maximum. No view is imported. -/
def ra (T : Type) [DecidableEq T] := extend (raModel T) RA.finalMem

def scInitial (m : Mem) : Mem × Slots T := (m, empty)
def tsoInitial (m : Mem) : XState T × Slots T := (xembed m, empty)
def raInitial (m : Mem) : RA.State T × Slots T := (RA.initial m, empty)

/-- The following final-memory tests leave control completion to the caller. -/
def scFinal (s : Mem × Slots T) (m : Mem) : Prop := s.1 = m

/-- Require empty FIFOs only at a drained final observation. -/
def tsoFinal (s : XState T × Slots T) (m : Mem) : Prop := s.1 = xembed m

def raFinal (s : RA.State T × Slots T) (m : Mem) : Prop := RA.finalMem s.1 = m

end Silmaril.Machine.MemInterface.V2.Sail.Futex
