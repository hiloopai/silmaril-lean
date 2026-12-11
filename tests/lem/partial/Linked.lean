module

import Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution.Thms
meta import Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution.Thms
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements

/-! # Check the original PPC bodies with the supplied library imports -/

open Silmaril.Logic.Lem Elaboration Pattern.Partial Library
open Tests.Supplements (arb guarded)

private def verify {t} (p : Standard.Prepared t) {r} (inc : Component p.rules r p.types)
    (h : Hooks (some r) p.types) (ss : Sources) : Check Nat :=
  match linkSourcesWith r p.types (OptionMap.guide.orElse h) ss with
  | .error e => .error e
  | .ok d => do
    let b := d.development
    let some _ := Linked.Image.verify? p inc b | reject default "unexpected set_option_map"
    let some c := Linked.Machine.verify? p inc b | reject default "unexpected machine selectors"
    let some _ := Linked.Substitution.verify? c | reject default "unexpected subst_var"
    return b.files.jobs.length

/-- Keep the guarded unfoldr and the HOL4 ordered-list interpretation
of the shared checkpoint. Only explicit cases opt into totalization. -/
private def runWith {t} (p : Standard.Prepared t) {r} (inc : Component p.rules r p.types)
    (prior : Adapter r p.types) (ht : t = r.target) (ss : Sources) : Check Nat :=
  let opt := p.pointOver inc prior
  let base := inc.trans (Pattern.Partial.component p.patterns r p.types)
  let ext := Component.right (D := p.types) (a := Lists.Unfoldr.rules t)
    (b := Pattern.Partial.rules p.patterns r) ht
  let hooks := ((Lists.Unfoldr.adapterWith guarded t p.groups).combine opt ht).hooks
  verify p (base.trans ext) hooks ss

private def run (t : Surface.Target) (ss : Sources) : Check Nat := do
  let files ← parseSources ss
  match Standard.prepare t files (profile := Tests.Supplements.profile t (ss.map Prod.fst)) with
  | .error e => .error e
  | .ok plan =>
    match t, plan with
    | .hol, p =>
      runWith p (Indreln.Source.Comparison.Setup.orderedBase p arb (.refl _))
        (Collections.Ordered.adapter p arb) rfl ss
    | _, p => runWith p (.refl _) p.adapter rfl ss

public def main (args : List String) : IO Unit := do
  let dir :: paths := args | throw (IO.userError "expected the root and source paths")
  let ss ← paths.mapM fun (path : String) => do
    return (path, ← IO.FS.readFile (System.FilePath.mk dir / path))
  for (name, t) in [("HOL4", Surface.Target.hol), ("Isabelle", .isabelle)] do
    match run t ss with
    | .error e => throw (IO.userError (name ++ " " ++ toString e))
    | .ok n => IO.println s!"{name} checked six named PPC bodies in {ss.length} files and {n} jobs"
