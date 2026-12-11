module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked
meta import Silmaril.Logic.Lem.Shallow.Standard

/-!
# Appending to OCaml Light definitions

The [source equations](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1336-L1339)
recurse on the first argument. The payload has two constructors here.
`linked` recovers the equations in the client. The executable guards
check the order of two different payloads. The source replay in
`tests/lem/recursion` uses the original payload type.
-/
@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split.Example
open Elaboration
open scoped Shallow
set_option maxRecDepth 65000

def inputs := lem_files% [
  "caml_typedef.lem" => "type definition = First | Last
type definitions =
 | Ds_nil
 | Ds_cons of definition * definitions
let rec
definitions_snoc Ds_nil d = Ds_cons d Ds_nil
and
definitions_snoc (Ds_cons d ds) d' = Ds_cons d (definitions_snoc ds d')
",
  "client.lem" => "open import Caml_typedef
let once = definitions_snoc Ds_nil First
let twice = definitions_snoc once Last
let ordered = match twice with Ds_cons First (Ds_cons Last Ds_nil) -> true | _ -> false end"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
variable (isa : Bool)
def prepared := (Shallow.success (Standard.prepare (target isa) inputs.val) (by cases isa <;> lem_rfl)).val
abbrev policy := (rules (prepared isa).groups (target isa)).union (prepared isa).rules rfl

def source := inputs.link (policy isa) (prepared isa).types (adapter (prepared isa)).hooks
  (by cases isa <;> lem_rfl)
abbrev dev := (source isa).development
def site := (site? (dev isa) ["Caml_typedef","definitions_snoc"]).get (by cases isa <;> lem_rfl)

theorem linked : Nonempty (Linked (site isa) (prepared isa).groups) :=
  (site isa).linked (.adapter _)

private def result : Check Bool := do
  let _ := (dev isa).world.types
  let e ← (dev isa).exported ⟨⟨default,"Client"⟩,[⟨default,"ordered"⟩]⟩ .bool
  return e.term.value (dev isa).world.runtime Fin.elim0

#guard (result false).toOption == some true
#guard (result true).toOption == some true

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split.Example
