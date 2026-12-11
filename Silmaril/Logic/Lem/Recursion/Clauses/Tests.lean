module

import Silmaril.Logic.Lem.Recursion.Clauses.Pats3
import Silmaril.Logic.Lem.Recursion.Clauses.Written.Read
meta import Silmaril.Logic.Lem.Recursion.Clauses.Written.Read
meta import Silmaril.Logic.Lem.Recursion.Clauses.Pats3

/-! # Scope, order, descent and selected arithmetic in clause groups -/

namespace Silmaril.Logic.Lem.Recursion.Clauses.Tests
open Core Elaboration

private def both (ok : Surface.Target → Bool) := ok .hol && ok .isabelle

private def source := (Pats3.sources.lookup "pats3.lem").getD ""

private def inputs (src : String) := Pats3.sources.dropLast ++ [("pats3.lem", src)]

private def run (t : Surface.Target) (ss : Sources) : Check (Nat × Bool) :=
  (parseSources ss).bind fun fs => (Standard.prepare t fs).bind fun p =>
    let i := Component.right (a := rules t) (b := p.rules) (D := p.types) rfl
    let a := p.parameterOver i (adapter p)
    let j := i.trans (Pattern.Partial.Parameter.component p.patterns _ p.types)
    (linkFilesWith _ _ a.hooks fs).bind fun b => do
      let some x := Shallow.value? b ["Pats3", "test41"] ⟨0, Sum.add⟩ | reject default "test41"
      let some f := Shallow.value? b ["Pats3", "test44"] ⟨0, Sum.fold⟩ | reject default "test44"
      let some g := Shallow.value? b ["Pats3", "test45"] ⟨0, Sum.step⟩ | reject default "test45"
      let reader := Written.bundle p j a.hooks
      let recovered := (CrossTarget.Scheduled.sites b.files).any fun site =>
        site.pub.values.contains "test44" && (reader.install
          (site.through.rules_eq.symm.trans b.files.extension.rules_eq)
          (site.through.types_eq.symm.trans b.files.extension.types_eq) site.install).isSome
      unless recovered do reject default "unread group"
      let ok := (Sum.check? p j b 2 x f g).isSome && (Sum.check? p j b 3 x f g).isNone
      let total : List Nat → Nat := f.apply Fin.elim0
      return (total [2,4,2], ok)

private def client (t : Surface.Target) : Check (List Nat) :=
  (parseSources (Pats3.sources ++ [("client.lem", Pats3.client)])).bind fun fs =>
    (Standard.prepare t fs).bind fun p =>
      let i := Component.right (a := rules t) (b := p.rules) (D := p.types) rfl
      (linkFilesWith _ _ (p.parameterOver i (adapter p)).hooks fs).bind Pats3.observe

#guard both fun t => (client t).toOption == some [9, 5, 5, 0, 14, 13]

private def rows (place : Position) (flip : Bool) :=
  let clauses := place.arrange flip "test44 [] = 0" "test45 x = x + (2:nat)"
    "test44 (x :: xs) = test45 x + test44 xs"
  (source.splitOn "let rec test44").head! ++ "let rec " ++ String.intercalate "\n    and " clauses

#guard both fun t => (run t Pats3.sources).toOption == some (14, true)
#guard both fun t => [Position.first, .middle, .last].all fun p => [true, false].all fun flip =>
  (run t (inputs (rows p flip))).toOption == some (14, true)

-- The recursive lowering must use the actual method. The independent
-- arithmetic claim must detect even a change to a same-typed method.
private def altered := Pats3.sources.map fun (k, s) => (k, s.replace "let (+) = natAdd" "let (+) x y = y")
#guard both fun t => (run t altered).toOption == some (0, false)
#guard both fun t => (run t (inputs (source.replace "(2:nat)" "(3:nat)"))).toOption == some (17, false)

private def rejects (before after : String) :=
  both fun t => Id.run do
    let .ok fs := parseSources (inputs (source.replace before after)) | return false
    let .ok p := Standard.prepare t fs | return false
    let i := Component.right (a := rules t) (b := p.rules) (D := p.types) rfl
    return !(linkFilesWith _ _ (p.parameterOver i (adapter p)).hooks fs).isOk

#guard rejects "test44 xs" "test44 (x :: xs)"
#guard rejects "test44 [] = 0" "test44 [] = test44 []"
#guard rejects "x + (2:nat)" "test44 [x] + (2:nat)"
#guard rejects "test45 x = x" "test45 x = test45 x"
#guard rejects "test44 xs" "test44 xs and test44 [] = 7"
#guard rejects "test44 [] =" "test44 _ ="
#guard rejects "(x :: xs)" "(x :: x)"
#guard rejects "(2:nat)" "2"
#guard rejects "(x:nat) y = x+y" "(x:nat) y = test41 x (x+y)"
#guard rejects "((x, y) as z)" "((x, y) as x)"

-- Different input and result types. Strict mode requires no arbitrary
-- values for this complete group. The last row constrains the first.
private def score := "open import Num
let rec score (ok :: rest) = award ok + score rest
    and score [] = 0
    and award b = if b then (3:nat) else 0"

private def complete (t : Surface.Target) : Check Nat :=
  (parseSources (inputs score)).bind fun fs => (Standard.prepare t fs).bind fun p =>
    (linkFilesWith _ _ (adapter p).hooks fs).bind fun b => do
      let some x := Shallow.value? b ["Pats3", "score"] ⟨0, fn .bool .nat⟩ | reject default "score"
      let f : List Bool → Nat := x.apply Fin.elim0
      return f [true, false, true, true]

#guard both fun t => (complete t).toOption == some 9

end Silmaril.Logic.Lem.Recursion.Clauses.Tests
