module

import Silmaril.Formats.Parser.Category.Thms
import Silmaril.Formats.Parser.Lattice.Thms

/-!
# Examples of relational parsers over `Bytes`, `String` and `Nat` carriers
-/

namespace Silmaril.Formats.Parser.Relation.Examples

open CategoryTheory
open Silmaril.Formats.Parser
open Silmaril.Formats.Tokenization (Bytes)

/-! ## Bytes: the existing interface is the byte specialization -/

example : (Parser.identity : BytesParse Bytes) = ParseAST.ident := rfl

example : (Parser.total (fun b : Bytes => b.length) : BytesParse Nat) =
    ParseAST.graph List.length := rfl

/-- One byte parses to its value. -/
def oneByte : BytesParse Nat := fun b n => ∃ x, b = [x] ∧ x.toNat = n

example : oneByte [0x2A] 42 := ⟨0x2A, rfl, rfl⟩

/-! ## Nat carrier -/

/-- A natural number parses to its parity. -/
def parity : NatParse Bool := ParseAST.graph fun n => n % 2 == 1

/-- An even number parses to its half; odd numbers are rejected. -/
def halve : ParseAST Nat Nat := fun n m => n = 2 * m

theorem halve_functional : ParseAST.Functional halve := fun _ _ _ h h' => by
  change _ = _ at h h'; omega

/-- Pulling `parity` back along `halve` reads the parity of the half. -/
example : ParseAST.pull halve parity 6 true := ⟨3, rfl, rfl⟩

example : ¬ ParseAST.accepts (ParseAST.pull halve parity) 7 := fun ⟨_, m, h, _⟩ => by
  change 7 = 2 * m at h; omega

/-- `halve` is functional, so pulling along it preserves binary meets. -/
example (R T : NatParse Bool) :
    ParseAST.pull halve (R ⊓ T) = ParseAST.pull halve R ⊓ ParseAST.pull halve T :=
  ParseAST.pull_inf_of_functional halve_functional R T

/-- `⊤` pulls back to the even numbers: `halve` is not total. -/
example : ParseAST.pull halve (⊤ : NatParse Bool) 7 false ↔ False :=
  ⟨fun ⟨m, h, _⟩ => by change 7 = 2 * m at h; omega, False.elim⟩

/-- Precomposition with a function is the functional pullback. -/
example : ParseAST.pull (ParseAST.graph fun n : Nat => 2 * n) parity =
    ParseAST.precomp (fun n => 2 * n) parity :=
  ParseAST.pull_graph _ _

/-! ## String carrier -/

/-- A string that is exactly one character parses to that character. -/
def singleChar : StringParse Char := fun s c => s = String.singleton c

/-- Pulling the one-character format back along a `Nat → String` function. -/
example :
    ParseAST.pull (ParseAST.graph fun n : Nat => if n = 0 then "a" else "bc") singleChar 0 'a' :=
  ⟨"a", rfl, rfl⟩

/-! ## Fixed levels and categories -/

example (X Y : FixedAST Nat Bool) : Limits.prod X Y = X ⊓ Y := FixedAST.prod_eq_inf X Y

example (X Y : FixedAST Nat Bool) : Limits.coprod X Y = X ⊔ Y := FixedAST.coprod_eq_sup X Y

example : (ParseAST.cartesian (fun n : Nat => 2 * n) parity).carrier 3 = 6 := rfl

example : FixedObj Nat ≌ FixedAST Bytes Nat := FixedAST.fixedObjEquiv Nat

example : ParserObj.{0} ≌ ParseAST.CarrierObj.{0, 0} Bytes := ParseAST.parserObjEquiv

end Silmaril.Formats.Parser.Relation.Examples
