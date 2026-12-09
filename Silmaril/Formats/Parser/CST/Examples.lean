module

import Silmaril.Formats.Parser.CST.Thms

namespace Silmaril.Formats.Parser.CST.Examples

open CategoryTheory
open Silmaril.Formats.Parser Silmaril.Formats.Tokenization

/-- Two derivations of the byte `0x00` as `true`, plus one of `0x01` as `false`. -/
private def ambiguous : BytesCST Bool where
  Cst := Fin 3
  yield i := if i.val = 2 then [0x01] else [0x00]
  ast i := i.val ≠ 2

example : ParseCST.support ambiguous [0x00] true := ⟨(0 : Fin 3), rfl, rfl⟩

/-- The two witnesses of the ambiguous parse survive composition with an AST map. -/
private def negate : ParseCST Bool Bool := ⟨Bool, fun b => b, fun b => !b⟩

example : (ParseCST.comp ambiguous negate).yield ⟨((0 : Fin 3), true), rfl⟩ = [0x00] := rfl
example : (ParseCST.comp ambiguous negate).ast ⟨((1 : Fin 3), true), rfl⟩ = false := rfl

/-- Erasure lands in the fixed-AST relational category of the byte parser interface. -/
example : (ParseCST.eraseFixed Bool).obj ambiguous [0x01] false := ⟨(2 : Fin 3), rfl, rfl⟩

/-- Every span maps uniquely into the canonical span of its support. -/
example : Subsingleton (ambiguous ⟶ ParseCST.ofRel (ParseCST.support ambiguous)) :=
  inferInstance

end Silmaril.Formats.Parser.CST.Examples
