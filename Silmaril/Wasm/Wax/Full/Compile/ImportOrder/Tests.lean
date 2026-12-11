module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # Source witnesses for the export order of Wax import blocks

Exercise the parser, production lowering, resolver and target validation.
Observe the exports in payload order, including each name and global index.
-/

namespace Silmaril.Wasm.Wax.Full.Compile.ImportOrder.Tests

meta section

private def observe (src : String) (features : List (Feature × Bool)) :
    Option (List (String × Nat)) := do
  let opts : Options := { features }
  let ast ← (frontEndString opts src).toOption
  let out ← (Pipeline.toOutput opts ast).toOption
  out.payload.exports.mapM fun e => do
    guard (e.kind == .global)
    return (e.name, e.index)

private def onFlag := [(Feature.compactImportSection, true)]

private def two := "#[export] const z: i32 = 0;
import \"env\" { #[export] const a: i32; #[export] const b: i32; }"

#guard observe two [] == some [("a", 0), ("b", 1), ("z", 2)]
#guard observe two onFlag == some [("z", 2), ("a", 0), ("b", 1)]
#guard observe ("#![feature = \"compact-import-section\"]\n" ++ two) [] ==
  some [("z", 2), ("a", 0), ("b", 1)]

private def mixed := "#[export] const z: i32 = 0;
import \"env\" { #[export] const a: i32; const hidden: i32; #[export] const b: i32; }"

#guard observe mixed [] == some [("a", 0), ("b", 2), ("z", 3)]
#guard observe mixed onFlag == some [("z", 3), ("a", 0), ("b", 2)]

-- The compact option leaves a singleton inline.
#guard observe "#[export] const z: i32 = 0; import \"env\" { #[export] const a: i32; }"
  onFlag == some [("a", 0), ("z", 1)]

end

end Silmaril.Wasm.Wax.Full.Compile.ImportOrder.Tests
