module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # All jobs of two named sources, including a fresh constructor batch -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.Examples
open Elaboration
open scoped Shallow
set_option maxRecDepth 4096

def files := lem_files% [
  "client.lem" => "import Lib
    assert seen : Lib.B.yes Lib.B.Tag
    let id x = x
    lemma general : forall b. (fun x -> true) (id b)",
  "lib.lem" => "module B = struct
    type t = | Tag
    let {ocaml} skip = false
    val yes : t -> bool
    let yes x = true
  end"]

abbrev texts {ss} (_ : Shallow.Parsed ss) := ss

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
def project (isa : Bool) : Standard.Linked (target isa) (texts files) :=
  match isa with
  | false => lem_standard% files .hol
  | true => lem_standard% files .isabelle

theorem linked (isa) : Standard.linkSources (target isa) _ = .ok (project isa) := by
  cases isa <;> exact files.standard_ok (by decide +kernel)

theorem covers (isa : Bool) :
    let d := project isa
    ∃ x : BatchTree (Datatypes.profile d.prepared.groups) d.prepared.rules.target d.source.inputs
      (eraseBuild d.development), x.Matches (Datatypes.alignment d.prepared.groups) :=
  (Datatypes.reader (project isa).prepared).covers _ rfl (by cases isa <;> decide +kernel)

/-- Recover the original files in dependency order. The inactive binding
and the signed header remain in this syntax even though neither has a job. -/
theorem order (isa : Bool) :
    (project isa).development.order = files.val.reverse := by cases isa <;> lem_rfl

def shape {v} (q : Obligation v) :=
  (q.key, q.sentence.params, q.sentence.depth)

theorem displayed (isa : Bool) :
    (project isa).development.obligations.map shape =
      [(["Client", "seen"], 0, 0), (["Client", "general"], 1, 1)] := by
  cases isa <;> decide +kernel

theorem observed (isa : Bool) : (project isa).development.claims.map Claim.run = [true] := by
  cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Reconstruction.Whole.Examples
