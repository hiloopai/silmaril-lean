module

public import Silmaril.Calculi.ForspControlCategory.Normalized.Effects.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.TraceAdequacy.Examples.Thms

/-! # Compile a checked mutable poll once and vary its primitive model -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized.Examples

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Normalization Normalization.Examples
open TraceAdequacy.Examples (Log logger)

def atoms : Atoms Sorts ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.unit, .unit⟩
  left_inv := by rintro ⟨⟨⟩, ⟨⟩⟩; rfl
  right_inv := by rintro ⟨⟩; rfl

def counter : Encoding (Atoms Sorts) Counter sig.Instr :=
  ⟨Unit, Nat, Unit, atoms, Equiv.ulift, Equiv.punitEquivPUnit⟩

def letters : Encoding (Atoms Sorts) Log sig.Instr :=
  ⟨Unit, FreeMonoid Bool, Unit, atoms, (FreeMonoid.freeMonoidCongr Equiv.ulift).toEquiv,
    Equiv.punitEquivPUnit⟩

def polling : Program Unit Unit := translateRTL counter.opcode admitted
def looping : Program Unit Unit := translateRTL counter.opcode spinning

def machine (M : Institution.Model (May Counter) sig) : ForspControl.Spec Unit Unit Nat :=
  ForspControl.spec (fun _ => .unit) (counter.instr M.raw)

def logging : ForspControl.Spec Unit Unit (FreeMonoid Bool) :=
  ForspControl.spec (fun _ => .unit) (letters.instr (embed Silmaril.Elgot.WriterT.stateEmbedding logger).raw)

end Silmaril.Calculi.ForspControlCategory.Normalized.Examples
