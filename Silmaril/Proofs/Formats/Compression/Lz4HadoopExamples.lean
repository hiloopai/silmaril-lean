module

public import Silmaril.Formats.Compression.Lz4Hadoop.Vectors
public import Silmaril.Formats.Compression.Lz4Hadoop.Defs
import Silmaril.Formats.Compression.Lz4Hadoop.Thms
import all Init.Data.Array.Basic

public section

namespace Silmaril.Proofs.Formats.Compression.Lz4HadoopExamples

open Silmaril.Formats.Compression.Lz4Hadoop
open Silmaril.Formats.Compression.Lz4Hadoop.Vectors

private def decodesTo (stored out : List UInt8) : Bool :=
  match decode out.length stored with
  | .ok result => decide (result = out)
  | .error _ => false

private theorem of_decodesTo {stored out : List UInt8} (check : decodesTo stored out = true) :
    Frames stored out := by
  unfold decodesTo at check
  split at check
  · rename_i result decoded
    have same : result = out := of_decide_eq_true check
    subst same
    exact (decode_sound decoded).1
  · exact absurd check Bool.false_ne_true

theorem c1 : Frames dictionaryC1 plainC1 := of_decodesTo (by decide +kernel)
theorem v11 : Frames dictionaryV11 plainV11 := of_decodesTo (by decide +kernel)
theorem twoFrames : Frames (dictionaryC1 ++ dictionaryV11) (plainC1 ++ plainV11) :=
  of_decodesTo (by decide +kernel)

end Silmaril.Proofs.Formats.Compression.Lz4HadoopExamples
