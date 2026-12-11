module

public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Installed
public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Tests
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Two higher-order receivers for the same bare Lem lambda -/

@[expose] public section
open Silmaril.Logic.Lem
open scoped Shallow
open Core
namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped.ReceiverTests
set_option maxRecDepth 60000

def input := lem_files% [
  "receivers.lem" => "open import Base Client
val receiveThree : (three -> bool) -> bool
let receiveThree f = f flatVal
val receiveTwo : (two -> bool) -> bool
let receiveTwo f = f nestedVal
let goodThree = receiveThree (fun x -> tag x x)
let goodTwo = receiveTwo (fun x -> tag x x)"]

def project (isa : Bool) := input.resume (Tests.project isa) (by cases isa <;> lem_rfl)

def get (isa flat : Bool) :=
  (installed? (CrossTarget.Spine.standard (project isa))
    ["Receivers", if flat then "goodThree" else "goodTwo"] ⟨[], .bool⟩ [] 32).get
    (by cases isa <;> cases flat <;> lem_rfl)

theorem selected (isa flat : Bool) :
    Tests.selected (get isa flat).body.result.tree =
      some (if flat then 3 else 2, [Tests.key flat, Tests.key flat]) := by
  cases isa <;> cases flat <;> apply of_decide_eq_true <;> lem_rfl

theorem answers (isa flat : Bool) : (get isa flat).source.value.apply Fin.elim0 = flat := by
  cases isa <;> cases flat <;> lem_rfl

theorem meaning (isa flat : Bool) :
    (get isa flat).denote Fin.elim0 (fun i => i.elim0) = flat :=
  ((get isa flat).denotes Fin.elim0 (fun i => i.elim0)).symm.trans (answers isa flat)

/-- The two plain receivers agree at the common erased function type. -/
def receiver (isa flat : Bool) :=
  (public? (project isa) ["Receivers", if flat then "receiveThree" else "receiveTwo"]
    ⟨[], .arr (.arr Tests.carrier .bool) .bool⟩ 32).get (by cases isa <;> cases flat <;> lem_rfl)

theorem same_receiver (isa : Bool) :
    (receiver isa true).saved.value.apply Fin.elim0 = (receiver isa false).saved.value.apply Fin.elim0 := by
  cases isa <;> lem_rfl

def receiverKey (isa flat : Bool) : Ty 0 := (receiver isa flat).key.val

theorem domains (isa flat : Bool) : receiverKey isa flat = .arr (.arr (Tests.key flat) .bool) .bool := by
  refine of_decide_eq_true ?_
  cases isa <;> cases flat <;> lem_rfl

theorem distinct_domains (isa : Bool) : receiverKey isa true ≠ receiverKey isa false := by
  rw [domains, domains]
  decide +kernel

/-- Each continuation is checked independently against the same imports. -/
def conflicts := lem_files% [
  "bad_three.lem" => "open import Base Client Receivers let bad = receiveThree (fun (x : two) -> tag x x)",
  "bad_two.lem" => "open import Base Client Receivers let bad = receiveTwo (fun (x : three) -> tag x x)",
  "mixed_three.lem" => "open import Base Client Receivers let bad = receiveThree (fun x -> tag x nestedVal)",
  "mixed_two.lem" => "open import Base Client Receivers let bad = receiveTwo (fun x -> tag x flatVal)",
  "wrong_type.lem" => "open import Base Client Receivers let bad = receiveThree (fun x -> tag (x : two) (x : two))"]

def diagnostics (isa : Bool) : List (Option String) :=
  let d := project isa
  conflicts.val.map fun file =>
    match Elaboration.linkAfter d.prepared.hooks d.development [file] with
    | .ok _ => none
    | .error e => some e.message

theorem rejects (isa : Bool) :
    let wrong := some "conflicting tuple grouping in mixed application"
    let mixed := some "undetermined or inconsistent source tuple grouping"
    diagnostics isa = [wrong, wrong, mixed, mixed, some "conflicting source tuple grouping"] := by
  cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Classes.Grouping.Scoped.ReceiverTests
