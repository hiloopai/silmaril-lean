module

import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
import Silmaril.Logic.Lem.Reconstruction.Whole.Union
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Two installation readers share a fixed carrier table across files -/

namespace Silmaril.Logic.Lem.Reconstruction.Whole.UnionTests
open Elaboration
open scoped Shallow
set_option maxRecDepth 4096

private def files := lem_files% [
  "client.lem" => "import Lib type u = | Here
    val both : u -> Lib.t -> bool
    let both x y = true
    assert seen : both Here Lib.There",
  "lib.lem" => "type t = | There"]

private abbrev texts {ss} (_ : Shallow.Parsed ss) := ss
private def project (isa : Bool) : Standard.Linked (if isa then .isabelle else .hol) (texts files) :=
  match isa with
  | false => lem_standard% files .hol
  | true => lem_standard% files .isabelle

private def atPath {t} (a : Standard.Prepared t) (k : Key) : Contract.Law (Datatypes.contract a.groups) :=
  fun {w v _ s _ _} x => s.path = k ∧ w.rules = some a.rules ∧ w.types = a.types ∧ v.types = a.types ∧
    Datatypes.law a.groups x

private def spec {t} (a : Standard.Prepared t) (k : Key) : Alignment (Datatypes.profile a.groups) :=
  {Datatypes.alignment a.groups with install := atPath a k}

private def part {t} (a : Standard.Prepared t) (k : Key) : ReaderAt (spec a k) (some a.rules) a.types where
  expression := ((Datatypes.reader a).atTypes a.types).expression
  install {_ s _ _} hr hd i :=
    if e : s.path = k then
      ((Datatypes.reader a).install hr i).map fun ⟨ok⟩ =>
        ⟨ok.elim fun x h => ⟨x, e, hr, hd, i.extension.types_eq.trans hd, h⟩⟩
    else none

-- Neither component covers this development alone.
example (isa : Bool) :
    let d := project isa
    ((part d.prepared ["Client"]).files? d.development.files rfl rfl).isNone ∧
      ((part d.prepared ["Lib"]).files? d.development.files rfl rfl).isNone := by
  cases isa <;> decide +kernel

-- Both selected declarations have evidence at the very same carriers.
-- Ordinary jobs after the installations use the first reader.
example (isa : Bool) :
    let d := project isa
    let A := (spec d.prepared ["Client"]).union (atPath d.prepared ["Lib"])
    ∃ x : BatchTree _ d.prepared.rules.target d.source.inputs (eraseBuild d.development), x.Matches A :=
  ((part (project isa).prepared ["Client"]).union (part (project isa).prepared ["Lib"]).install).covers
    _ rfl rfl (by cases isa <;> decide +kernel)

-- The policy-only interface shares the same traversal.
example (isa : Bool) :
    let d := project isa
    let R := (Reader.ordinary (some d.prepared.rules)).union (Datatypes.reader d.prepared).install
    (R.files? d.development.files rfl).isSome := by cases isa <;> decide +kernel

end Silmaril.Logic.Lem.Reconstruction.Whole.UnionTests
