module

import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
import Silmaril.Logic.Lem.Recursion.Signed.Examples
meta import Silmaril.Logic.Lem.Recursion.Signed.Examples

/-! # Standard signed recursion with a logical comparator that has no evaluator -/

open Silmaril.Logic.Lem Core Library Recursion.Signed

private def sources {ss} (_ : Shallow.Parsed ss) := ss

private def probe (t : Surface.Target) (src : Elaboration.Sources) : Elaboration.Check Unit :=
  (Standard.linkSources t src (some Tests.Numbers.predicates)).bind fun d => do
    let h := Numbers.Rational.Realizes.eq_types d.prepared.rationals
    let u ← d.development.exported ⟨⟨default, "Num"⟩, [⟨default, "rationalPowInteger"⟩]⟩
      (type Numbers.Rational.ty Scalar.integer)
    let f : Rat → Int → Rat := @Term.value _ (Numbers.Rational.types d.prepared.types) _ _
      (d.development.world.runtimeAt (d.development.files.extension.types_eq.trans h.symm)) u.term Fin.elim0
    for x in [(-2 : Rat), 0, 2] do
      for j in [(-7 : Int), -1, 0, 1, 6] do
        unless f x j == x ^ j do Elaboration.reject default "wrong power"

public def main : IO Unit := do
  let src := sources Examples.rationalFiles
  for t in [Surface.Target.hol, .isabelle] do
    IO.ofExcept ((probe t src).mapError toString)
    let mutations := [
      ("e = 0", "e = 1"), ("e > 0", "e > 1"), ("e + 1", "e - 1"), ("e - 1", "e + 1"),
      ("e - 1", "e - 2"), ("e + 1", "e + 0"), ("(+) = integerAdd", "(+) = integerMinus"),
      ("(-) = integerMinus", "(-) = integerAdd"), ("(>) = integerGreater", "(>) = (=)"),
      ("let (=) = unsafe_structural_equality", "let (=) x y = true"),
      ("rationalPowInteger b (e - 1) * b", "b * rationalPowInteger b (e - 1)"),
      ("rationalPowInteger b (e + 1) / b", "b / rationalPowInteger b (e + 1)"),
      ("rationalPowInteger b (e + 1)", "rationalPowInteger (b * b) (e + 1)")]
    for (x, y) in mutations do
      let changed := src.map fun (file, s) => (file, s.replace x y)
      unless changed != src do throw (IO.userError s!"missing mutation {x}")
      match Standard.linkSources t changed (some Tests.Numbers.predicates) with
      | .ok _ => throw (IO.userError s!"accepted {y}")
      | .error err =>
        unless err.message.contains "cannot certify both" do throw (IO.userError s!"{y} rejected before checker: {err}")
    IO.println s!"{repr t} exercised 15 rational power values and rejected {mutations.length} mutations"
