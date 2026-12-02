module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Tokenization.Thms
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs

public section
namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Tokenization.Examples
open Silmaril.Formats.Tokenization.Bitstream
open Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples

theorem identity_code : encode identity = [false, false, true, false] := by decide
theorem omega_closed : Closed omega := by decide
theorem omega_size : (encode omega).length = 18 := by decide

/-- An 18-bit closed program prefix, followed by arbitrary data, uses the actual parser. -/
theorem omega_prefix (tail : Bits) : consume omega (encode omega ++ tail) = some tail :=
  consume_eq_some_iff.mpr rfl

theorem identity_truncated : parsePrefix [false, false, true] = none := by decide
theorem trailing_bit_rejected : decode (encode identity ++ [true]) = none := by decide
theorem wrong_term_rejected : consume identity (encode omega) = none := by decide

/-- An octet convention does not silently trim padding to recover a 4-bit term. -/
theorem padded_octet_rejected : decode (octetsMSB [0x20]) = none := by decide

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Tokenization.Examples
