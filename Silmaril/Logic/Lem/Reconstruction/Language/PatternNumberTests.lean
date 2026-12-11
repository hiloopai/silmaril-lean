module

import Silmaril.Logic.Lem.Reconstruction.Language.Empty
import Silmaril.Logic.Lem.Reconstruction.Language.PatternNumber
import Silmaril.Logic.Lem.Reconstruction.Language.PatternNumberRead
meta import Silmaril.Logic.Lem.Reconstruction.Language.PatternNumberRead

/-! # A non-arithmetic carrier with three registered operations -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns.Number.Tests
open Core Elaboration
open Classes.Adapter (numeralClass conversion)

private abbrev ord : Classes.Class :=
  ⟨["Basic_classes","Ord"], [("<=", .arr (.param 0) (.arr (.param 0) .bool))], false⟩

private abbrev minus : Classes.Class :=
  ⟨["Num","NumMinus"], [("-", .arr (.param 0) (.arr (.param 0) (.param 0)))], false⟩

private def decl : Surface.DeclNode :=
  .classDef true ⟨default, "Numeral"⟩ (.ty ⟨default, "a"⟩) []

private def ns := Namespace.table [] [] [] { sources := [(numeralClass.path, decl)] }
private def impl (c : Classes.Class) (a : Ty 0) : Classes.Adapter.Note :=
  .factory (["Instances"] ++ c.path) ⟨c, ⟨⟨0, a⟩, []⟩, false⟩ none

private def classes : Notes := [.cls numeralClass [conversion], .cls ord [0], .cls minus [0]]
private def notes (a : Ty 0) := [impl numeralClass a, impl ord a, impl minus a] ++ classes

set_option maxRecDepth 16384 in
private def test : Methods (notes .bool) ns (.bool : Ty 0) :=
  (read? (notes .bool) ns .bool 4).get (by decide +kernel)

private def x : Surface.Name := ⟨default, "x"⟩

example : Binds ns [] [] ⟨default, .lit (.num "7" 7)⟩ .bool [] [] [] (notes .bool) :=
  .number test

example : Binds ns [] [] ⟨default, .add x 7⟩ .bool [("x", .bool)] ["x"] [] (notes .bool) :=
  .shifted test

/-- The presence of the three class headers alone cannot supply
any of the closed dictionaries. -/
example : IsEmpty (Methods classes ns (.bool : Ty 0)) := ⟨fun u => by
  have h := u.le.dictionary.selected.derivable
  change Classes.Derivable [] _ at h
  generalize u.le.cls = c at h
  cases h with | use _ _ h => contradiction⟩

local instance : TypeModel := .unit

private def factories : @Model .unit names := fun s _ δ =>
  if h : s.body = .prod (.arr .bool (.arr .bool .bool)) .bool then
    h.symm ▸ ((fun _ b => b), true)
  else (s.body.denote δ).point

private def ops : @Ops .unit 0 Fin.elim0 :=
  {(Inputs.unused .unit).ops Fin.elim0 |>.patterns with factories}

private def le (b : Bool) : Bool := test.le.value ops.factories Fin.elim0 (test.threshold ops 7) b
private def sub (b : Bool) : Bool := test.sub.value ops.factories Fin.elim0 b (test.threshold ops 7)

/- Conversion yields false. Both order and subtraction return the
second argument, discriminating the two directions of application. -/
set_option maxRecDepth 16384 in
example (l : Pattern.Locals 0) (ρ : @Env _ _ .unit Fin.elim0 l.ctx)
    (σ : @Env _ _ .unit Fin.elim0 (l.ctx.push .bool)) (b : Bool) :
    (Tree.shifted test 7 "x").Matches ops b l ρ σ ↔ b = true ∧ ρ.push (a := .bool) false = σ := by
  have hl : le b = b := by cases b <;> decide +kernel
  have hs : sub b = false := by cases b <;> decide +kernel
  erw [Tree.shifted_succ test (k := 6)]
  change le b = true ∧ ρ.push (a := .bool) (sub b) = σ ↔ _
  rw [hl, hs]

#guard (read? (notes (Library.Scalar.atom ["Num"] "int32")) ns (Library.Scalar.atom ["Num"] "int32" : Ty 0)).isSome
#guard !(read? (notes .nat) ns (.bool : Ty 0)).isSome
#guard !(read? (notes .bool) (.mk [] [] []) (.bool : Ty 0)).isSome
#guard [0,1,2].all fun i => !(read? ((notes .bool).eraseIdx i) ns (.bool : Ty 0)).isSome

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns.Number.Tests
