module

import Silmaril.Wasm.Component.Reference.DirectLift.Root.Defs
meta import Silmaril.Wasm.Component.Reference.DirectLift.Root.Defs

/-! # Two direct lifts of a single Core function -/

namespace Silmaril.Wasm.Component.Reference.DirectLift.Root.Checks

private meta def m : Wasm.Module where
  types := [⟨[⟨true, [], .func ⟨[], [.num (.int .i32)]⟩⟩]⟩]
  funcs := [⟨⟨0⟩, [], [.intConst .i32 (-1)]⟩]
  exports := [⟨"all", .func ⟨0⟩⟩]

private meta def c (name : String) : Syntax.Component Wasm.Module :=
  [.coreModule m, .coreInstance (.instantiate 0 []), .alias (.coreExport 0 name .func),
   .type (.func { params := [], result := some (.prim .s32) }), .canon (.lift 0 [] 0),
   .export_ { name := "signed" } ⟨.func, 0⟩ none,
   .type (.func { params := [], result := some (.prim .u32) }), .canon (.lift 0 [] 1),
   .export_ { name := "unsigned" } ⟨.func, 2⟩ none]

-- The second lift has frame index 2 but function id 1.
#guard (prepare? (c "all") []).any fun s =>
  s.shared.funcs.length == 1 && s.funcs.length == 2 &&
  s.exports.map (fun (n, f) => (n, f.idx)) == [("signed", 0), ("unsigned", 1)]
#guard (prepare? (c "absent") []).isNone
#guard (prepare? [.import_ { name := "dict" } (.coreModule 0)] []).isNone

end Silmaril.Wasm.Component.Reference.DirectLift.Root.Checks
