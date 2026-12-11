module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Init.Control.State
import Silmaril.Logic.Lem.Pattern.Partial.Standard
meta import Silmaril.Logic.Lem.Pattern.Partial.Standard

/-! # Shared types and independent bindings in nested matches over records -/

namespace Silmaril.Logic.Lem.Standard.LocalMatch.RecordTests
open Core Elaboration
open scoped Shallow

-- machineDefInstructionSemantics.lem, lines 102–112 (NOTICES/Lem/LICENSE).
-- The original expressions use local types and a one-cell substitute for Map.
private def files := lem_files% [
  "types.lem" => "type location = Flexible of bool | Rigid
type action = Read_reg of bool * location | Write
type state = <| remaining : list action; val_soln : bool |>
module Map = struct let insert key v old = if key then v else old end",
  "reader.lem" => "open import Types
let reg_read_action s vr =
  match s.remaining with
  | Read_reg r v :: rem' ->
      match v with
      | Flexible uv ->
          <| remaining = rem';
             val_soln = Map.insert uv vr s.val_soln |>
      end
  end",
  "client.lem" => "open import Reader Types
val read : bool -> bool -> bool -> bool
let read k replacement old =
  let s = <| remaining = [Read_reg true (Flexible k);Write]; val_soln = old |> in
  let after = reg_read_action s replacement in
  after.val_soln
assert hit : read true true false
assert clear : read true false true
assert retained : read false false true"]

private def inspect (t : Surface.Target) (fs : List Surface.File) :=
  (prepare t fs).bind fun p =>
    (linkFilesWith _ _ p.pointHooks fs).map fun b =>
      let state := Library.Scalar.atom ["Types"] "state"
      let key := ["Reader", "reg_read_action"]
      let sig : Scheme := ⟨0, .arr state (.arr .bool state)⟩
      (Shallow.value? b key sig).isSome && (b.world.bodyAt key).isSome && b.claims.length == 3

private def strictError (t : Surface.Target) : Option String :=
  match linkFiles t files.val with
  | .ok _ => none
  | .error e => some e.message

example (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :
    inspect t files.val = .ok true ∧ strictError t = some "pattern coverage unproved" := by
  rcases ok with rfl | rfl <;> constructor <;> lem_rfl

private def sources {ss} (_ : Shallow.Parsed ss) := ss

private def edit (a b : String) := (sources files).map fun (n, s) =>
  (n, if n == "reader.lem" then s.replace a b else s)

private def observe (t : Surface.Target) (ss : Sources) : Check (List Bool) := do
  let fs ← parseSources ss
  match prepare t fs with
  | .error e => .error e
  | .ok p => (linkFilesWith _ _ p.pointHooks fs).map fun b => b.claims.map Claim.run

-- Only the selected cell changes. Shadowing the parameter by the
-- register in the first row changes the result of the second call.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  let covered := edit "      end" "      | Rigid -> s end | _ -> s"
  (linkSources t covered).toOption.any (fun x =>
      x.development.claims.map Claim.run == [true,false,true]) &&
  (observe t (sources files)).toOption == some [true,false,true] &&
    (observe t (edit "r v ::" "vr v ::")).toOption == some [true,true,true] &&
    [edit "r v ::" "r r ::", edit "s.val_soln" "s.unknown",
     edit "s.val_soln" "v.val_soln", edit "remaining = rem'" "remaining = vr",
     edit "      end" "      | Rigid -> <| s with val_soln = uv |> end"].all fun bad =>
       !(observe t bad).isOk

end Silmaril.Logic.Lem.Standard.LocalMatch.RecordTests
