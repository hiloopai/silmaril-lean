module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Sites
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Two links of the same list interface and a client with a datatype installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples

open Core Shallow
open scoped Shallow

def files := lem_files% ["list.lem" =>
"val (::) : forall 'a. 'a -> list 'a -> list 'a

declare ascii_rep function (::) = `cons`
declare hol      target_rep function cons = infix `::`
declare ocaml    target_rep function cons = infix `::`
declare isabelle target_rep function cons = infix `#`
declare coq      target_rep function cons = infix `::`
",
"client.lem" => "import List
let before x = x
type flag = | On | Off
let sample = On
val prepend : bool -> list bool -> list bool
let prepend = before List.cons
assert yes : exists (b MEM prepend true []). b
assert no : exists (b MEM prepend false []). b"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

def project (isa : Bool) := files.standard (target isa) (by cases isa <;> decide +kernel)

variable (isa : Bool)

abbrev world := (project isa).development.world
abbrev history := (project isa).development.files.extension
abbrev retain := retainSites (project isa).foreignSites

def printer : Elaboration.Job → Option String
  | .install _ ⟨_, .directive (.termRep _ .function _ [] (.operator .default text))⟩ _ => some text
  | _ => none

def claim (yes : Bool) :=
  namedClaim (project isa).development ["Client", if yes then "yes" else "no"]
    (by cases isa <;> cases yes <;> decide +kernel)

abbrev mono : Ty 0 := .arr .bool (.arr (.list .bool) (.list .bool))

def prepend := (value? (project isa).development ["Client", "prepend"] ⟨0, mono⟩).get
  (by cases isa <;> decide +kernel)

def cons := (value? (project isa).development ["List", "cons"] Recursion.Spine.Cons.scheme).get
  (by cases isa <;> decide +kernel)

def body : Term (world isa).frag Fin.elim0 mono := .global ⟨⟨0, mono⟩, (prepend isa).symbol, Fin.elim0⟩

def ref : Ref (world isa).frag 0 := ⟨Recursion.Spine.Cons.scheme, (cons isa).symbol, fun _ => .bool⟩

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples
