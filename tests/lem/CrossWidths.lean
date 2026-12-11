module

import Silmaril.Logic.Lem.CrossTarget.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Thms
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import tests.lem.library.words.Logical
meta import tests.lem.library.words.Logical
import Lean.Data.Json

/-! Inspect both Machine_word links with release widths. Never force an interpretation. -/

open Silmaril.Logic.Lem CrossTarget
open Lean (Json toJson)

private def preset (t : Surface.Target) : Standard.Profile t :=
  {Tests.Standard.mathematical t with words? := some Tests.Words.release}

private theorem profile_eq (t : Surface.Target) :
    preset t = {Standard.mathematical t with words? := some Library.Word.Configuration.release} := by
  unfold preset
  rw [Tests.Standard.mathematical_eq t, Tests.Words.release_eq]

private def labels {t ss} (d : Standard.Linked t ss) :=
  (d.development.obligations.map (·.key)).filter (·.head? == some "Machine_word")

private def report {ss} (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss)
    (l : Standard.linkSources .hol ss (profile := preset .hol) = .ok h)
    (r : Standard.linkSources .isabelle ss (profile := preset .isabelle) = .ok i) : Json :=
  let types : Option (PLift ((world h).types = (world i).types)) :=
    if ls : h.prepared.layouts.isEmpty && i.prepared.layouts.isEmpty then
      some ⟨linked_types_eq l r (by
        simp only [Bool.and_eq_true, List.isEmpty_iff] at ls
        exact ls.1.trans ls.2.symm) (by rfl)⟩
    else none
  let base := Json.mkObj [("hol", toJson (labels h)), ("isa", toJson (labels i)),
    ("sameTypes", toJson types.isSome)]
  match inspected : inspectCoverage h i true with
  | .error e => base.mergeObj (.mkObj [("error", toJson (toString e))])
  | .ok residual =>
    -- Read the outcome of the strict joint run without repeating either link.
    let strict : {v : Bool // v = (linkSources ss true (profile := fun t =>
        {Standard.mathematical t with words? := some Library.Word.Configuration.release})).isOk} :=
      ⟨residual.val.isEmpty, by
        rw [← funext profile_eq]
        apply Bool.eq_iff_iff.mpr
        rw [linkSources_inspected (profile := preset) true l r, inspected]
        simp [residual.property.1, Except.isOk, Except.toBool]⟩
    let gaps := residual.val.map fun (path, decl) => Json.mkObj [
      ("keys", toJson ((sites path decl).map Site.key)),
      ("file", toJson decl.span.start.file), ("line", toJson decl.span.start.line)]
    base.mergeObj (.mkObj [("strict", toJson strict.val), ("gaps", toJson gaps)])

public def main (args : List String) : IO Unit := do
  let dir :: files := args | throw (IO.userError "expected checkout and closure")
  let ss ← files.mapM fun (path : String) => do return (path, ← IO.FS.readFile (System.FilePath.mk dir / path))
  let result := match h : Standard.linkSources .hol ss (profile := preset .hol),
      i : Standard.linkSources .isabelle ss (profile := preset .isabelle) with
    | .ok l, .ok r => report l r h i
    | .error e, _ => .mkObj [("error", toJson ("HOL4: " ++ toString e))]
    | _, .error e => .mkObj [("error", toJson ("Isabelle/HOL: " ++ toString e))]
  IO.println result.compress
