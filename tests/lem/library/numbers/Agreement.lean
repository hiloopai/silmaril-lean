module

import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
import Silmaril.Logic.Lem.Library.Numbers.Agreement.Thms
meta import Silmaril.Logic.Lem.Library.Numbers.Agreement.Defs
meta import Silmaril.Logic.Lem.CrossTarget.Thms

/-! # Jointly check Num with the full real and predicate tables -/

open Silmaril.Logic.Lem Library Library.Numbers
open Tests.Numbers (reals predicates)

private def profile (t : Surface.Target) : Standard.Profile t := { reals? := some (reals t) }

private def link (ss : Elaboration.Sources) :=
  CrossTarget.linkSources ss false (some predicates) profile

private theorem link_eq (ss : Elaboration.Sources) :
    link ss = CrossTarget.linkSources ss false (some Standard.fullPredicates)
      (fun t => { reals? := some (Standard.fullReals t) }) := by
  have h : profile = fun t => { reals? := some (Standard.fullReals t) } :=
    funext fun t => by rw [profile, Tests.Numbers.reals_eq]
  rw [link, Tests.Numbers.predicates_eq, h]

private def keys {t ss} (b : Standard.Linked t ss) :=
  (b.prepared.numbers.operations.map Op.key ++ Scalar.externals.map Scalar.External.key).filter Agreement.common

/-- The checked facts include the assumptions of `Agreement.entails` and
an actual binding for each of the 106 distinct keys. -/
private def test (files : Elaboration.Sources) :
    Elaboration.Check {d : CrossTarget.Linked files false // link files = .ok d ∧
      d.hol.prepared.types = d.isa.prepared.types ∧
      d.hol.prepared.reals?.isSome = d.isa.prepared.reals?.isSome ∧
      keys d.hol = keys d.isa ∧ (keys d.hol).length = 106 ∧ (keys d.hol).Nodup ∧
      ∀ k ∈ keys d.hol, ∃ s, ∃ x : (Agreement.fragment d.hol d.isa).Const s, x.key = k} :=
  match ok : link files with
  | .error e => .error e
  | .ok d => do
    let some hd := d.typesEq? ok | Elaboration.reject default "unexpected generated witness layout"
    have eq := d.hol.development.files.extension.types_eq.symm.trans
      (hd.down.trans d.isa.development.files.extension.types_eq)
    let ks := keys d.hol
    if on : d.hol.prepared.reals?.isSome = d.isa.prepared.reals?.isSome then
      if slots : ks = keys d.isa ∧ ks.length = 106 ∧ ks.Nodup then
        if installed : (ks.all (Agreement.admitted d.hol d.isa)) then
          return ⟨d, rfl, eq, on, slots.1, slots.2.1, slots.2.2,
            fun k mem => Agreement.binding _ _ eq on (List.all_eq_true.mp installed k mem)⟩
        else Elaboration.reject default "missing primitive installation"
      else Elaboration.reject default "unexpected shared keys"
    else Elaboration.reject default "different real profiles"

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the pinned Lem library directory")
  let files ← ["bool.lem", "basic_classes.lem", "num.lem"].mapM fun (name : String) => do
    let s ← IO.FS.readFile (System.FilePath.mk dir / name)
    return (name, s)
  let size ← IO.ofExcept (((test files).map (fun d => (keys d.val.hol).length)).mapError toString)
  IO.println s!"Joint Num audit passed with matching carriers and {size} common installed keys."
