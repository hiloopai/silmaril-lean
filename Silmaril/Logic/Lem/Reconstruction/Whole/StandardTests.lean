module

import all Silmaril.Logic.Lem.Reconstruction.Whole.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Combined datatype and positive-rule installations in a reversed import -/

namespace Silmaril.Logic.Lem.Reconstruction.Whole.StandardTests
open Elaboration
open scoped Shallow
set_option maxRecDepth 65536

def files := lem_files% [
  "client.lem" => "import Lib
    indreln [P : bool -> bool -> bool -> bool witness type W; check chk;
      outputs : input -> output -> output -> list]
      seed : forall (x : bool). x ==> P x true false
    assert seen : P (Lib.ok Lib.Tag) true false
    assert swapped : P (Lib.ok Lib.Tag) false true",
  "lib.lem" => "type t = | Tag
    val ok : t -> bool
    let ok x = true
    let {ocaml} inactive = true
    val first : forall 'a ''n. ''n >= 1 => vector 'a ''n -> 'a
    let first xs = xs.[0]
    val relay : list bool -> bool
    val scan : list bool -> bool
    let rec relay xs = scan xs
    and scan xs = match xs with
      | [] -> true
      | x :: ys -> if x then relay ys else false
    end"]

abbrev texts {ss} (_ : Shallow.Parsed ss) := ss

def project (isa : Bool) : Standard.Linked (if isa then .isabelle else .hol) (texts files) :=
  match isa with
  | false => lem_standard% files .hol
  | true => lem_standard% files .isabelle

theorem linked (isa) : Standard.linkSources _ _ = .ok (project isa) := by
  cases isa <;> exact files.standard_ok (by decide +kernel)

theorem covered (isa : Bool) : (readLinked? (project isa)).isSome := by
  cases isa <;> decide +kernel

def checked (isa : Bool) := (readLinked? (project isa)).get (covered isa)

theorem matched (isa : Bool) :
    (checked isa).tree.Matches (Expression.Read.Combined.Guarded.alignment (project isa).prepared
      (Bundle.standard (project isa).prepared).law) :=
  (checked isa).matches

/-- The reader covers even the false claim. -/
theorem observed (isa : Bool) : (project isa).development.claims.map Claim.run = [true, false] := by
  cases isa <;> lem_rfl

theorem projected (isa : Bool) :
    (goals (project isa).development (checked isa).tree (matched isa)).map GoalTree.claim =
      (project isa).development.obligations :=
  goals_eq _ _ _

/-- Fuel exhaustion drops the entire certificate. -/
theorem tooShallow (isa : Bool) : (readLinked? (project isa) 0).isNone := by
  cases isa <;> decide +kernel

end Silmaril.Logic.Lem.Reconstruction.Whole.StandardTests
