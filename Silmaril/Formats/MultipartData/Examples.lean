module

public import Silmaril.Formats.MultipartData.Json

namespace Silmaril.Formats.MultipartData.Examples

json_data literalName := r#"[0,1,2,{"hello":[0,1,2,3,4,5,6,7]}]"# exposing [3, "hello", 5], [3]

json_data keys := r#"{"a_b":true,"a":{"b":false},"":null,"0":[],"x.y":"\ud800",
  "\ud800":-0.00,"😀":-12345678901234567890123456789.0123e-4000,"root":{}}"#
  exposing ["a_b"], ["a", "b"], [""], ["0"], ["x.y"], [utf16[0xd800]], ["😀"], ["root"], []

json_data _root_.Silmaril.Formats.MultipartData.Examples.Rooted.data := "[null]" exposing [0]

end Silmaril.Formats.MultipartData.Examples
