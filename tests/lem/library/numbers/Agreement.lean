module

import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
import Silmaril.Logic.Lem.Library.Numbers.Agreement.Defs
meta import Silmaril.Logic.Lem.Library.Numbers.Agreement.Defs

/-! # Common primitive installations in two independent links of the pinned Num file -/

open Silmaril.Logic.Lem Library Library.Numbers
open Tests.Numbers (reals predicates)

private def link (t : Surface.Target) (ss : Elaboration.Sources) :=
  Standard.linkSources t ss (some predicates) (some (reals t))

private theorem link_eq (t : Surface.Target) (ss : Elaboration.Sources) :
    link t ss = Standard.linkSources t ss (some Standard.fullPredicates) (some (Standard.fullReals t)) := by
  rw [link, Tests.Numbers.predicates_eq, Tests.Numbers.reals_eq]

private def keys {t ss} (b : Standard.Linked t ss) :=
  (b.prepared.numbers.operations.map Op.key ++ Scalar.externals.map Scalar.External.key).filter Agreement.common

private def test (files : Elaboration.Sources) : Elaboration.Check String :=
  (link .hol files).bind fun h =>
  (link .isabelle files).bind fun i => do
    let ks := keys h
    unless ks == keys i && ks.length == 106 && ks == ks.eraseDups do
      Elaboration.reject default "unexpected shared keys"
    for k in ks do
      unless Agreement.admitted h i k do Elaboration.reject default s!"missing installation of {k}"
    let result := CrossTarget.compare h i false
    let joint := match result with
      | .ok _ => "Joint source comparison passed"
      | .error e => s!"Joint source comparison diagnostic: {e}"
    return s!"{ks.length} common keys installed on both selections. {joint}"

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the pinned Lem library directory")
  let files ← ["bool.lem", "basic_classes.lem", "num.lem"].mapM fun (name : String) => do
    let s ← IO.FS.readFile (System.FilePath.mk dir / name)
    return (name, s)
  IO.println (← IO.ofExcept ((test files).mapError toString))
