module

public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Read both imported tuple instances through unsigned local lets -/

@[expose] public section
open Silmaril.Logic.Lem
open scoped Shallow
open Core Reconstruction Reconstruction.Expression
namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped.Tests
set_option maxRecDepth 60000

def input := lem_files% [
  "base.lem" => "class (Tag 'a) val tag : 'a -> 'a -> bool end
instance forall 'a 'b. (Tag ('a * 'b)) let tag x y = false end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x y = true end
type flat = bool * bool * bool
type nested = bool * (bool * bool)
let keep x = x",
  "client.lem" => "open import Base
type three = flat
type two = nested
let flatVal = (true,false,true)
let nestedVal = (true,(false,true))
let before = let x = keep (flatVal : three) in tag x x
let after = let x = flatVal in let x = keep (nestedVal : two) in tag x (if tag x x then x else nestedVal)
val use : three -> bool
let use x = tag x x"]

def project (isa : Bool) := input.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

abbrev build (isa : Bool) := (project isa).development
abbrev world (isa : Bool) := (build isa).world
def context (isa : Bool) (ns : Elaboration.Namespace) :=
  let notes := (project isa).prepared.classes.readNotes (w := world isa) (build isa).files.extension.rules_eq
  (Adapter.inventory notes ns).context

def lookup? (isa : Bool) (name : String) (a : Ty 0 := .bool) :=
  Shape.definition? (build isa) ["Client", name] ⟨[], a⟩
    (forms := fun ns => Form (world isa) (context isa ns) ns [])
    (fun _ => code) (fun _ => ready) (fun _ => rule)
    (fun ns => Shape.hint (world isa) ns []) (fun ns => proposer _ (context isa ns) ns)
    (fun _ => plan) 24

def carrier : Ty 0 := .prod .bool (.prod .bool .bool)
def expr (isa flat : Bool) :=
  (lookup? isa (if flat then "before" else "after")).get (by cases isa <;> cases flat <;> lem_rfl)

def function (isa : Bool) :=
  (lookup? isa "use" (.arr carrier .bool)).get (by cases isa <;> lem_rfl)

theorem answers (isa flat : Bool) : (expr isa flat).saved.value.apply Fin.elim0 = flat := by
  cases isa <;> cases flat <;> lem_rfl

theorem lowers (isa flat : Bool) :
    let u := (expr isa flat).saved
    Elaboration.Lowers (world isa) u.ns [] [] Fin.elim0 u.rhs.val .bool (u.value.saved u.available).erase :=
  (expr isa flat).saved.result.lowers (licensed (project isa).prepared.classes (build isa).files.extension.rules_eq rfl)

theorem typing (isa flat : Bool) :
    let u := expr isa flat
    let ns := u.saved.ns
    Shape.Typed (registered (world isa).lookup) (Elaboration.Shape.sourceScheme (world isa) ns)
      ns [] (rule (w := world isa) (ctx := context isa ns) (ns := ns))
      [] Fin.elim0 (.empty _) u.saved.rhs.val u.key :=
  (expr isa flat).tracks.typing

/-- Inspect the actual outer call after any number of local bindings. -/
def selected {w : Elaboration.World} {ns : Elaboration.Namespace} {ctx : Adapter.Context}
    {ls : List String} {Γ : Ctx 0 ls.length} {e a} :
    Tree w.lookup ns [] (Form w ctx ns []) ls Γ e a → Option (Nat × List (Ty 0))
  | .letIn _ _ body | .lam _ _ body => selected body
  | .form (.call c, _) _ => do
    if h : 0 < c.ref.symbol.needs.length then
      let r ← (c.ref.dicts.tree ⟨0,h⟩).root
      return (r.profile.spec.plain.arity, c.domains)
    else none
  | _ => none

def key (flat : Bool) : Ty 0 := if flat then TupleShape.tuple [.bool,.bool,.bool] else carrier

theorem choices (isa flat : Bool) :
    selected (expr isa flat).saved.result.tree =
      some (if flat then 3 else 2, [key flat, key flat]) := by
  cases isa <;> cases flat <;> apply of_decide_eq_true <;> lem_rfl

theorem signed_domain (isa : Bool) :
    selected (function isa).saved.result.tree = some (3, [key true, key true]) := by
  cases isa <;> apply of_decide_eq_true <;> lem_rfl

open Classes.Reconstruction in
def unscoped (isa flat : Bool) : Bool :=
  (Read.definition? (build isa) ["Client", if flat then "before" else "after"] ⟨[], .bool⟩
    (X := fun ns => Indexed.Form (world isa) (context isa ns) ns [])
    (fun _ => Indexed.code) (fun _ => Indexed.ready)
    (fun ns => (Indexed.proposer _ (context isa ns) ns).step) 24).isSome

theorem missing_local (isa flat : Bool) : unscoped isa flat = false := by
  cases isa <;> cases flat <;> lem_rfl

/-- The outer x in after is unused. Giving its initializer the
other key does not change the emitted term or the selected method. -/
def wrongHint (isa : Bool) (ns : Elaboration.Namespace) : Shape.Hint [] := fun q δ =>
  if q.locals.isEmpty && q.type == carrier then Elaboration.Shape.keyAt q.type (key false)
  else Shape.hint (world isa) ns [] 128 q δ

def forged (isa : Bool) : Bool × Bool :=
  let u := expr isa false
  let ns := u.saved.ns
  let q : Site [] := ⟨[], Fin.elim0, u.saved.rhs.val, .bool⟩
  let t := u.saved.value.saved u.saved.available
  let ext := proposer (world isa) (context isa ns) ns (ps := [])
  let guess := wrongHint isa ns
  ((Shape.propose ns guess ext 24 q (.empty _) (some u.key.val) t).isSome,
    (Shape.read? ns guess ext plan 24 q (.empty _) u.key t).isSome)

theorem rejects_forged (isa : Bool) : forged isa = (true, false) := by cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Classes.Grouping.Scoped.Tests
