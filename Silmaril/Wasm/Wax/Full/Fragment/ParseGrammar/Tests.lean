module

import Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Defs
meta import Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Defs
meta import Silmaril.Wasm.Wax.Full.Fragment.Parse.Defs

/-! # Signature fixtures: instances of `ParseGrammar.Thms`, run executably -/

namespace Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Tests

meta section

open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile

def sigs : List SigFun :=
  [⟨"add", [⟨"x", .i32⟩, ⟨"y", .i32⟩], some .i32⟩, ⟨"nop_", [], none⟩,
   ⟨"mix", [⟨"a", .i64⟩, ⟨"b", .f32⟩, ⟨"c", .f64⟩], some .f64⟩]

#guard sigs.all SigFun.valid
#guard spell (sigsPToks sigs) ==
  "fn add ( x : i32 , y : i32 ) -> i32 { } fn nop_ ( ) { } fn mix ( a : i64 , b : f32 , c : f64 ) -> f64 { } "
#guard (Silmaril.Wasm.Wax.parseString (spell (sigsPToks sigs))).toOption.isSome
#guard checkParserAgrees (spell (sigsPToks sigs))
-- Invalid names are outside the subset.
#guard !(SigFun.valid ⟨"fn", [], none⟩)
#guard !(SigFun.valid ⟨"f", [⟨"if", .i32⟩], none⟩)

end

end Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Tests
