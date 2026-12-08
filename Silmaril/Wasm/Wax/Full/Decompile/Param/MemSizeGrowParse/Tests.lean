module

import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! # Source syntax at the two expression boundaries and the plain writer's bytes -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.Tests

open Silmaril.Wasm.Wax.Full MemSizeGrow

private def pair : List Wasm.MemoryType := [⟨.i32, ⟨0, none⟩⟩, ⟨.i64, ⟨0, some 1⟩⟩]

example := writer_source pair .i64 (.grow ⟨1⟩ (.size ⟨1⟩))
  (by simp [pair]; decide) (by exact ⟨rfl, rfl⟩) (by constructor <;> cbv)

private meta def cursor (e : Chain) (suffix : String) (stop : Token) : Bool := (do
  let ts ← (lex ("; " ++ e.text ++ suffix).toUTF8).toOption
  let ((y, .call), j) ← ((Parse.expr ts (kinds e).length 0 false).run 1).toOption | none
  let t ← ts[j]?
  return j == 1 + (kinds e).length && t.tok == stop && relocInstr Loc.dummy y == e.wax
  : Option Bool).getD false

#guard cursor (.size ⟨0⟩) ";" .semi
#guard cursor (.grow ⟨128⟩ (.grow ⟨10⟩ (.size ⟨127⟩))) ");" .rparen

private meta def parsed (a : Wasm.AddrType) (e : Chain) : Bool :=
  let ms := [⟨.i32, ⟨1, none⟩⟩, ⟨.i64, ⟨0, some 2⟩⟩, ⟨.i64, ⟨0, none⟩⟩]
  match RoundTrip.sourcePrefix (core ms a e) with
  | .ok p => relocModule Loc.dummy p == ast ms a e
  | .error _ => false

#guard parsed .i32 (.grow ⟨0⟩ (.size ⟨0⟩))
#guard parsed .i64 (.grow ⟨2⟩ (.grow ⟨1⟩ (.size ⟨2⟩)))

-- Syntax alone does not validate indices or operand widths.
#guard (parseString (source [] .i64 (.size ⟨10⟩))).isOk
#guard !parsed .i64 (.size ⟨10⟩)
#guard !parsed .i64 (.grow ⟨1⟩ (.size ⟨0⟩))
#guard !(parseString "fn f_0: t_0() -> i32 { m_0.grow(m_0.size(); }").isOk

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.Tests
