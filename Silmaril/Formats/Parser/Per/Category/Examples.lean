module

import Silmaril.Formats.Parser.Per.Category.Thms

/-!
# Examples: parser PERs in `Formats.PerCat`
-/

namespace Silmaril.Formats.Parser.Per.Category.Examples

open CategoryTheory
open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.ParseAST

/-- A partial decoder (even numbers to their halves): its parser PER is the existing
decoder PER. -/
example : (perOf (ParseAST.ofPartial fun n : Nat => if n % 2 = 0 then some (n / 2) else none)).toPER =
    Silmaril.Formats.PER.ofDecoder fun n : Nat => if n % 2 = 0 then some (n / 2) else none :=
  toPER_perOf_ofPartial _

/-- `n` parses to `n / 2` rounded down or up (as in `Silmaril.Formats.Parser.Per.Examples`). -/
def halves : NatParse Nat := fun n m => m = n / 2 ∨ m = (n + 1) / 2

theorem per_halves (s t : Nat) : per halves s t := by
  have h : ∀ n, per halves 0 n := fun n => by
    induction n with
    | zero => exact per_of_parse (a := 0) (.inl rfl) (.inl rfl)
    | succ n ih => exact per_trans ih (.single ⟨(n + 1) / 2, .inr rfl, .inl rfl⟩)
  exact per_trans (per_symm (h s)) (h t)

/-- The nondeterministic `halves` parser has a single class in `PerCat`: its quotient
is a subsingleton, although raw overlap does not connect `0` and `3` directly. -/
example : Subsingleton (PerObj.toPerCat.obj (perFunctor.obj ⟨Nat, Nat, halves⟩)).denotation :=
  ⟨fun p q => Quotient.inductionOn₂ p q fun x y => Quotient.sound (per_halves x.1 y.1)⟩

/-- Rounding down is one parse of `halves`, so the identity carrier and AST maps form a
square from `graph (· / 2)` to `halves`. -/
def floorToHalves : (⟨Nat, Nat, ParseAST.graph (· / 2)⟩ : ParseAST.Obj.{0, 0}) ⟶ ⟨Nat, Nat, halves⟩ :=
  ⟨id, id, fun _ _ h => .inl h.symm⟩

/-- Its image in `PerCat` sends the class of `n` to the class of `n`. -/
example (x : {s // ((perFunctor.obj ⟨Nat, Nat, ParseAST.graph (· / 2)⟩).per.toPER).Dom s}) :
    (PerObj.toPerCat.map (perFunctor.map floorToHalves)).hom (Quotient.mk _ x) =
      Quotient.mk _ ⟨x.1, per_halves x.1 x.1⟩ :=
  rfl

/-- The same image computed by the existing `relationsToPER`. -/
example : PerObj.toPerCat.map (perFunctor.map floorToHalves) =
    Silmaril.Formats.relationsToPER.map (Obj.toEncCat₂.map floorToHalves) := rfl

end Silmaril.Formats.Parser.Per.Category.Examples
