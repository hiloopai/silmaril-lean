module

public import Silmaril.Calculi.Forth.Control.Normalized.Effects.Thms
public import Silmaril.Calculi.ForspControlCategory.Normalized.Examples.Defs

/-! # One admitted λRTL poll with a counter or an ordered log -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Normalized.Examples

open Silmaril.Isotope.Bridge.NamedFlat
open Normalization Normalization.Examples
open ForspControlCategory.Normalized (embed)
open ForspControlCategory.Normalized.Examples (counter letters)
open TraceAdequacy.Examples (logger)

def polling : Program Unit Unit := translateRTL counter.opcode admitted
def looping : Program Unit Unit := translateRTL counter.opcode spinning

def machine (M : Normalization.Institution.Model (May Counter) sig) : Spec Unit Unit Nat :=
  spec (fun _ => .unit) (counter.instr M.raw)

def logging : Spec Unit Unit (FreeMonoid Bool) :=
  spec (fun _ => .unit) (letters.instr (embed Silmaril.Elgot.WriterT.stateEmbedding logger).raw)

end Silmaril.Calculi.Forth.Control.Normalized.Examples
