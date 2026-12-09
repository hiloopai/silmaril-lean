module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Tests

meta section

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse

#guard identArgKinds ["x"] == [.ident "x"]
#guard identArgKinds ["x", "y", "z"] ==
  [.ident "x", .comma, .ident "y", .comma, .ident "z"]

/-- Production `expr` on `f(x, y);`, at arbitrary locations, against the lemma's shape. -/
def callCheck : Bool :=
  let ts : Array LToken := #[⟨.ident "f", ⟨0, 1⟩⟩, ⟨.lparen, ⟨1, 2⟩⟩, ⟨.ident "x", ⟨2, 3⟩⟩,
    ⟨.comma, ⟨3, 4⟩⟩, ⟨.ident "y", ⟨5, 6⟩⟩, ⟨.rparen, ⟨6, 7⟩⟩, ⟨.semi, ⟨7, 8⟩⟩]
  match (Parse.expr ts 5 0 false).run 0 with
  | .ok ((e, .call), 6) => relocInstr Loc.dummy e ==
      Decompile.Convert.mk (.call (Decompile.Convert.mk (.get (Decompile.Convert.ident "f")))
        [Decompile.Convert.mk (.get (Decompile.Convert.ident "x")),
         Decompile.Convert.mk (.get (Decompile.Convert.ident "y"))])
  | _ => false

#guard callCheck

/-- `f();` -/
def callNilCheck : Bool :=
  let ts : Array LToken := #[⟨.ident "f", ⟨0, 1⟩⟩, ⟨.lparen, ⟨1, 2⟩⟩, ⟨.rparen, ⟨2, 3⟩⟩,
    ⟨.semi, ⟨3, 4⟩⟩]
  match (Parse.expr ts 3 0 false).run 0 with
  | .ok ((_, .call), 3) => true
  | _ => false

#guard callNilCheck

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Tests
