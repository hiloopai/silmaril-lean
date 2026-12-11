module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Read
public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Linked
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Imported overloaded calls with identical Core operands -/

@[expose] public section
open Silmaril.Logic.Lem
open scoped Shallow
open Core Reconstruction.Expression
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Examples
set_option maxRecDepth 60000

def input := lem_files% [
  "base.lem" => "class (Tag 'a) val tag : 'a -> 'a -> bool end
instance forall 'a 'b. (Tag ('a * 'b)) let tag x y = false end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x y = true end
class (Via 'a) val via : 'a -> 'a -> bool end
default_instance forall 'a. Tag 'a => (Via 'a) let via = tag end",
  "client.lem" => "open import Base
val flat : bool
let flat = via (true,false,true) (true,false,true)
val nested : bool
let nested = via (true,(false,true)) (true,(false,true))"]

def project (isa : Bool) := input.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

abbrev build (isa : Bool) := (project isa).development
abbrev world (isa : Bool) := (build isa).world
def context (isa : Bool) (ns : Elaboration.Namespace) :=
  let notes := (project isa).prepared.classes.readNotes (w := world isa) (build isa).files.extension.rules_eq
  (Adapter.inventory notes ns).context

def lookup? (isa flat : Bool) :=
  Read.definition? (build isa) ["Client", if flat then "flat" else "nested"] ⟨[],.bool⟩
    (X := fun ns => Form (world isa) (context isa ns) ns [])
    (fun _ => code) (fun _ => ready)
    (fun ns => (proposer _ (context isa ns) ns).step) 12

def expr (isa flat : Bool) := (lookup? isa flat).get (by cases isa <;> cases flat <;> lem_rfl)

theorem answers (isa flat : Bool) : (expr isa flat).value.apply Fin.elim0 = flat := by
  cases isa <;> cases flat <;> lem_rfl

theorem lowers (isa flat : Bool) :
    let u := expr isa flat
    Elaboration.Lowers (world isa) u.ns [] [] Fin.elim0 u.rhs.val .bool (u.value.saved u.available).erase :=
  (expr isa flat).result.lowers (licensed (project isa).prepared.classes (build isa).files.extension.rules_eq rfl)

/-- The source tree accounts for the two original operands and the
selected factory under any interpretation of the exported symbols. -/
theorem interprets (isa flat : Bool) {T : TypeModel} (M : @Model T (world isa).frag)
    (hd : M.reduct (world isa).data = Data.model) (hl : M.reduct (world isa).lists = Lists.model) :
    let u := expr isa flat
    (u.value.saved u.available).value M Fin.elim0 =
      u.result.tree.denote M Fin.elim0 (meaning (ps := []) M Fin.elim0) (fun i => i.elim0) :=
  congrFun ((expr isa flat).result.eval hd hl (realizes (ps := []) M Fin.elim0 hd)) _

def saved (isa flat : Bool) : Term (world isa).frag Fin.elim0 (.bool : Ty 0) :=
  (expr isa flat).value.saved (expr isa flat).available

def carrier : Ty 0 := .prod .bool (.prod .bool .bool)

def operands (isa flat : Bool) : Option (Term (world isa).frag Fin.elim0 carrier ×
    Term (world isa).frag Fin.elim0 carrier) := do
  let second ← Read.argument? carrier (saved isa flat)
  let first ← Read.argument? carrier second.fn
  return (first.arg, second.arg)

def triple (isa : Bool) : Term (world isa).frag Fin.elim0 carrier :=
  let pair := (Data.pair .bool .bool).map (world isa).data
  let outer := (Data.pair .bool (.prod .bool .bool)).map (world isa).data
  .app (.app outer (.bool true)) (.app (.app pair (.bool false)) (.bool true))

theorem identical (isa flat : Bool) : operands isa flat = some (triple isa, triple isa) := by
  cases isa <;> cases flat <;> lem_rfl

/-- Use both class forms. The ordinary reader tries shorter prefixes
and isolated heads before it asks for the complete application. -/
def accepts (isa : Bool) (e : Surface.ExprNode) (flat : Bool) : Bool :=
  let ns := (expr isa flat).ns
  let c := context isa ns
  let r := (Reconstruction.proposer (world isa) c ns (ps := [])).sum (proposer _ c ns)
  (Read.read (world isa) ns _ _ r.step 12 [] Fin.elim0 e (saved isa flat)).isSome

/-- Every argument erases to the same right-nested pair. Reusing
the other definition's term would invoke the wrong dictionary. -/
theorem swapped (isa flat : Bool) :
    accepts isa (expr isa (!flat)).rhs.val flat = false := by cases isa <;> cases flat <;> lem_rfl

def mixed (isa : Bool) : Option Surface.ExprNode := do
  let .app f _ := (expr isa true).rhs.val | none
  let .app _ x := (expr isa false).rhs.val | none
  return .app f x

/-- A prefix that fits the first operand cannot license the second. -/
theorem conflict (isa : Bool) : (mixed isa).map (fun e => accepts isa e true) = some false := by
  cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Examples
