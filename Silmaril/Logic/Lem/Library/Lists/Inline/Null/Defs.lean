module

public import Silmaril.Logic.Lem.ToIsabelle.Basic.Parsed
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Indreln.Compile.Symbols
public import Silmaril.Logic.Lem.Directives.Linker.Body
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

/-! # The empty-list test with the pinned default Eq instance -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Null
open Core Elaboration
open ToIsabelle.Basic.Example (table)
open scoped Shallow

/-- Selected bindings of Bool, Basic_classes and List from Lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE. -/
def files := lem_files% ["bool.lem" =>
"val not : bool -> bool
let not b = match b with | true -> false | false -> true end",
"basic_classes.lem" =>
"open import Bool
class ( Eq 'a )
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare isabelle target_rep function unsafe_structural_equality = infix `=`
val unsafe_structural_inequality : forall 'a. 'a -> 'a -> bool
let unsafe_structural_inequality x y = not (unsafe_structural_equality x y)
declare isabelle target_rep function unsafe_structural_inequality = infix `\\<noteq>`
default_instance forall 'a. (Eq 'a)
  let (=) = unsafe_structural_equality
  let (<>) = unsafe_structural_inequality
end
let inline {hol;isabelle} (=)  = unsafe_structural_equality
let inline {hol;isabelle} (<>) = unsafe_structural_inequality",
"list.lem" =>
"open import Bool Basic_classes
val null : forall 'a. list 'a -> bool
let null l = match l with [] -> true | _ -> false end"]

def site := lem_files% ["list.lem" => "let inline {isabelle} null l = (l = [])"]

def rhs : Surface.Expr :=
  ((site.val.head (by decide +kernel)).decls.findSome? fun d => match d.val with
    | .value (.inline ts b) => if selected .isabelle ts then (bindingRhs b).map Prod.snd else none
    | _ => none).get (by lem_rfl)

abbrev ty : Ty 1 := .arr (.list (.param 0)) .bool
abbrev sig : Signature := ⟨["a"], ty⟩

noncomputable section

/-- Keep the full predicate interpretation and compare its symbol by identity. -/
def basis := Basis.onWith (@Indreln.Compile.quantifierModel table) Indreln.Compile.quantifierEq
def full : @Sugar.Full table _ (basis table).reference := ToIsabelle.Basic.Example.full

def logical := ToIsabelle.Basic.Example.Checked.logic basis
def classRules := Classes.Adapter.rules .isabelle
def basic := logical.union classRules rfl
def pattern := Pattern.Linker.rules .isabelle table

def adapter : Adapter (basic.union pattern rfl) table :=
  ((ToIsabelle.Basic.Example.Checked.logical basis full).combine (Classes.Adapter.adapter .isabelle table) rfl).combine
    (Pattern.Linker.adapter .isabelle table) rfl

def linked := files.link _ table adapter.hooks (by lem_rfl)
abbrev finalWorld := linked.development.world

def before : Namespace :=
  ((linked.development.files.jobs.findSome? fun j => match j with
    | .definition ["List", "null"] ns .. => some ns
    | _ => none).get (by lem_rfl))

def visible := (Scope.bind {path := ["List"], visible := before} "null").visible

def checkRhs (body : Surface.Expr) :=
  Directives.Linker.checkAt (fun ps => synthWith finalWorld
    (adapter.hooks.expression _ linked.development.files.extension.rules_eq
      linked.development.files.extension.types_eq) visible ps 80) sig body

def replacement := (Shallow.success (checkRhs rhs) (by lem_rfl)).val

def original := lem_export% linked.development ["List", "null"] sig.scheme

end
end Silmaril.Logic.Lem.Library.Lists.Inline.Null
