module

public import Silmaril.Formats.Dasl.Json.Source.Defs
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Dasl.Json.Source

open Silmaril.Formats.Dasl.Json.Source

theorem textAt_bytes {source : KBytes} {start : Nat} {text : String}
    (wf : source.wf = true) (checked : TextAt source start text) :
    (source.toList.drop start).take text.utf8ByteSize = text.toUTF8.data.toList := by
  unfold TextAt at checked
  rw [KBytes.readLE_eq source wf] at checked
  split at checked
  · rename_i fits
    have actualLen : ((source.toList.drop start).take text.utf8ByteSize).length = text.utf8ByteSize := by
      simp only [List.length_take, List.length_drop]
      omega
    have expectedLen : text.toUTF8.data.toList.length = text.utf8ByteSize := rfl
    have actual := KBytes.unpack_leVal ((source.toList.drop start).take text.utf8ByteSize)
    have expected := KBytes.unpack_leVal text.toUTF8.data.toList
    rw [actualLen] at actual
    rw [expectedLen] at expected
    exact actual.symm.trans ((congrArg (KBytes.unpack text.utf8ByteSize) (Option.some.inj checked)).trans expected)
  · contradiction

end Silmaril.Proofs.Formats.Dasl.Json.Source
