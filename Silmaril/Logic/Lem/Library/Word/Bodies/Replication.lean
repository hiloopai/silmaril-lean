module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Natural
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

/-! # The Boolean instance of the release's List.replicate -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Shallow

set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

abbrev Replicate := Nat → Bool → List Bool
abbrev replicateTy := Ty.arr .nat (.arr .bool bits)
def replicateBinding := (binding? Text.replicate "replicate").get (by lem_rfl)

@[inline] def replicateTerm :=
  (success (functional (Compiled.withCleanBitSeq s t) (visible false)
    replicateBinding replicateTy) (by lem_rfl)).val

def replicateStep : Replicate → Replicate :=
  (Compiled.withCleanBitSeq s t).eval (replicateTerm s t)

/-- Run the compiled clause once per successor and once more at zero. -/
def runReplicate (step : Replicate → Replicate) (n : Nat) (x : Bool) : List Bool :=
  ((step^[n+1]) (fun _ _ => [])) n x

def replicateBits : Replicate := runReplicate (replicateStep s t)

end Silmaril.Logic.Lem.Library.Word.Bodies
