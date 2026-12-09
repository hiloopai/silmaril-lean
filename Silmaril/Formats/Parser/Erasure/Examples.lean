module

import Silmaril.Formats.Parser.Erasure.Thms

namespace Silmaril.Formats.Parser.Erasure.Examples

open CategoryTheory
open Silmaril.Formats.Parser Silmaril.Formats.Tokenization

/-- Two derivations of the byte `0x00` as `true`, plus one of `0x01` as `false`. -/
private def ambiguous : BytesCST Bool where
  Cst := Fin 3
  yield i := if i.val = 2 then [0x01] else [0x00]
  ast i := i.val ≠ 2

/-- The unit identifies the two derivations of `0x00`: both go to the same pair. -/
example : ((BytesCST.eraseAdj Bool).unit.app ambiguous).map (0 : Fin 3) =
    ((BytesCST.eraseAdj Bool).unit.app ambiguous).map (1 : Fin 3) := by
  rw [ParseCST.eraseASTAdj_unit_app]; rfl

/-- Over a fixed carrier, the unit keeps the AST map the identity. -/
example : ((BytesCSTOver.eraseAdj).unit.app ⟨Bool, ambiguous⟩).ast = id := rfl

/-- A sound square out of the support transposes to a witness map with the same
endpoint functions. -/
example (X : ParseCSTTotal.{0}) (Y : ParseAST.Obj.{0, 0})
    (g : ParseCSTTotal.erase.obj X ⟶ Y) :
    (ParseCSTTotal.eraseAdj.homEquiv X Y g).src = g.carrier := rfl

/-- String parsers: binary digits as their values. -/
private def bit : StringCST Nat where
  Cst := Bool
  yield b := if b then "1" else "0"
  ast b := b.toNat

example : ((StringCST.eraseAdj Nat).unit.app bit).map true = ⟨("1", 1), ⟨true, rfl, rfl⟩⟩ := by
  rw [ParseCST.eraseASTAdj_unit_app]; rfl
example : Reflective (ParseCST.canonicalAST String Nat) := inferInstance
example : Reflective (ParseCSTOver.canonical Nat) := inferInstance
example : NatCSTOver.eraseAdj = ParseCSTOver.eraseAdj Nat := rfl

/-- The legacy byte erasure into `ParserObj` has the reflected canonical span as right
adjoint. -/
example : ParseCSTOver.eraseObj ⊣ ParseAST.ParserObj.toCarrierObj ⋙ ParseCSTOver.canonical Bytes :=
  ParseCSTOver.eraseObjAdj

/-- Erasure of span isomorphism classes sends the identity span to the identity
relational carrier arrow. -/
example : SpanClass.supportFunctor.map (𝟙 (SpanClass.of Bytes)) = ParseAST.ident :=
  SpanClass.supportFunctor.map_id _

end Silmaril.Formats.Parser.Erasure.Examples
