module

public import Silmaril.Logic.Lem.Pattern.Expression.Linked

/-! # Checking original source using the public file linker and ordered clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Expression.Examples

open Core
open Elaboration (Extension World reject)

local instance : TypeModel := TypeModel.unit

def library : Elaboration.Sources :=
  [("base.lem", "val id : forall 'a. 'a -> 'a let id x = x let zero = false")]

/-- A small client for the shared layout. Install each definition before
checking the next job and observe the values of Boolean claims. -/
def runJobs {w v : World} (before : Extension World.initial w)
    (after : Extension (withPatterns w) v) : List Elaboration.Job → Result (List Bool)
  | [] => .ok []
  | job :: jobs => do
    if let .definition k ns spec rhs := job then
      let d ← definition (I := TypeModel.unit) (O := inferInstance) before after 128 k ns spec rhs
      return ← runJobs before (after.comp d.val.extension) jobs
    if let .claim _ ns _ e := job then
      let c := linked (I := TypeModel.unit) (O := inferInstance) before after ns [] 128
      let t ← c.check 128 .bool [] e
      return t.value v.model Fin.elim0 :: (← runJobs before after jobs)
    reject default "expected an ordinary definition or claim"

def run (src : String) : Result (List Bool) :=
  match Elaboration.linkSources .hol library with
  | .error e => .error e
  | .ok d => do
    let b := d.development
    let f ← Surface.parseFileNamed "client.lem" src
    let start := Elaboration.startScope b.exports f "Client"
    let ⟨(_, jobs), _⟩ ← Elaboration.layout .hol (Elaboration.origin f) 128 start f.decls
    runJobs b.files.extension (.id _) jobs

def client := "import Base
  module B = Base
  val choose : forall 'a. 'a -> list 'a -> 'a
  let choose fallback xs =
    match B.id xs with [] -> fallback | h :: _ -> B.id h end
  val select : (bool * list bool) -> bool
  let select (v, xs) = let (a, b) = (B.id v, xs) in choose a b
  assert empty : select (true, [])
  assert first : select (B.zero, [true; false])
  assert last : select (true, [false; true])"

/-- Repeated clauses in the grammar's recursive form, with no recursive calls. -/
def clauses := "let rec pick true (x, _) = x
  and pick _ (_, true) = true
  and pick false (_, false) = false"

def pick (src : String) (x y z : Bool) : Result Bool := do
  let f ← Surface.parseFile src
  let [⟨_, .value (.recursive _ bs)⟩] := f.decls | reject default "expected function clauses"
  let c := linked (I := TypeModel.unit) (O := inferInstance) (.id _) (.id _)
    (Elaboration.publicNames []) [] 128
  let ⟨t, _⟩ ← c.clauseBody 128 [] "pick" (.arr .bool (.arr (.prod .bool .bool) .bool)) bs
  return t.value (withPatterns World.initial).model Fin.elim0 x (y, z)

def negSource := "let f = function true -> false | false -> true end"

abbrev initial := withPatterns World.initial

def negTerm : Result (Closed initial.frag (.arr (.bool : Ty 0) .bool)) := do
  let f ← Surface.parseFile negSource
  let [⟨_, .value (.plain _ b)⟩] := f.decls | reject default "expected a definition"
  let c := linked (I := TypeModel.unit) (O := inferInstance) (.id _) (.id _)
    (Elaboration.publicNames []) [] 4
  return (← c.binding 4 b (.arr .bool .bool)).2

def neg (x : Bool) : Option Bool :=
  negTerm.toOption.map fun t => t.value initial.model Fin.elim0 x

end Silmaril.Logic.Lem.Pattern.Expression.Examples
