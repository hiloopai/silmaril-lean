module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked
meta import Silmaril.Logic.Lem.Shallow.Standard

/-! # An imported mutual family with a changing environment and no List import -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Example
open Elaboration
open scoped Shallow
set_option maxRecDepth 48000

def inputs := lem_files% [
  "syntax.lem" => "type expr = Var | Bind of decl and decl = Body of expr",
  "check.lem" => "open import Syntax
let rec visit (b:bool) (d:decl) : bool = match d with Body x -> free b x end
and free (b:bool) (e:expr) : bool = match e with
| Var -> b
| Bind d -> visit false d
end",
  "client.lem" => "open import Syntax Check
let observations = [free true Var; free true (Bind (Body Var)); visit true (Body Var)]"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
variable (isa : Bool)
def prepared := (Shallow.success (Standard.prepare (target isa) inputs.val) (by cases isa <;> lem_rfl)).val
abbrev policy := (rules (prepared isa).groups (target isa)).union (prepared isa).rules rfl

def source := inputs.link (policy isa) (prepared isa).types (adapter (prepared isa)).hooks
  (by cases isa <;> lem_rfl)
abbrev dev := (source isa).development
def site := (site? (dev isa) ["Check","visit"]).get (by cases isa <;> lem_rfl)

/-- Both original bodies lower and both equations hold in the client's runtime. -/
theorem simultaneous : Nonempty (Linked (site isa) (prepared isa).groups) :=
  (site isa).linked (.adapter _)

def observed : Check (List Bool) := do
  let _ := (dev isa).world.types
  let v ← (dev isa).exported ⟨⟨default,"Client"⟩, [⟨default,"observations"⟩]⟩ (.list .bool)
  return v.term.value (dev isa).world.runtime Fin.elim0

#guard [false, true].all fun t => (observed t).toOption == some [true, false, true]

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Example
