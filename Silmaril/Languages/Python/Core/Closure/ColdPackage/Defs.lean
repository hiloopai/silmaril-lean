module

public import Init

/-! # One cold package and its direct child

The caller starts with an empty closed import registry. The parent publishes
its empty namespace before executing its prefix. A single child may reenter
that exact parent for a named scalar. The child becomes a parent attribute
only on success, before the parent's named import binds its result. The
profile has no fallible parent suffix after the child succeeds. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.ColdPackage

abbrev Bindings := List (String × Int)

inductive ChildStep where
  | assign (name : String) (value : Int)
  | readParent (member target : String)
  | assertInteger (name : String) (expected : Int)
  deriving Repr

structure Plan where
  parentName : String
  parentOrigin : String
  childName : String
  childOrigin : String
  parentWrites : Bindings
  child : List ChildStep
  exportName : String
  exportValue : Int
  target : String
  assertResult : Bool
  deriving Repr

def Plan.fullChild (plan : Plan) : String := plan.parentName ++ "." ++ plan.childName

/-- Identities are the two distinct slots in one activation. There is no
alias or ambient loader that can escape with a slot from a failed activation. -/
inductive Slot where
  | parent | child
  deriving DecidableEq, Repr

inductive Event where
  | register (slot : Slot)
  | write (slot : Slot) (name : String) (value : Int)
  | readParent (name : String) (value : Option Int)
  | check (slot : Slot) (name : String) (value : Int)
  | publishChild
  | readChild (name : String) (value : Int)
  | remove (slot : Slot)
  deriving Repr, DecidableEq

inductive Error where
  | missingParentMember (member : String)
  | missingChildName (name : String)
  | assertion
  | invalidState
  deriving DecidableEq, Repr

structure Reached where
  trace : List Event := [] -- reverse execution order
  parent : Option Bindings := none
  child : Option Bindings := none
  published : Bool := false
  deriving Repr

def Reached.record (state : Reached) (event : Event) : Reached :=
  { state with trace := event :: state.trace }

def Reached.bind (state : Reached) (slot : Slot) (name : String) (value : Int) : Reached :=
  let reached := state.record (.write slot name value)
  let put (bindings : Bindings) := (name, value) :: bindings.filter (·.1 != name)
  match slot with
  | .parent => { reached with parent := reached.parent.map put }
  | .child => { reached with child := reached.child.map put }

def stepChild (state : Reached) : ChildStep → EStateM.Result Error Reached Unit
  | .assign name value => .ok () (state.bind .child name value)
  | .readParent member target =>
    let value := state.parent.bind (·.lookup member)
    let reached := state.record (.readParent member value)
    match value with
    | none => .error (.missingParentMember member) reached
    | some value => .ok () (reached.bind .child target value)
  | .assertInteger name expected =>
    let reached := state.record (.check .child name expected)
    match state.child.bind (·.lookup name) with
    | none => .error (.missingChildName name) reached
    | some actual => if actual == expected then .ok () reached else .error .assertion reached

def runChild (state : Reached) : List ChildStep → EStateM.Result Error Reached Unit
  | [] => .ok () state
  | step :: rest => match stepChild state step with
    | .ok () reached => runChild reached rest
    | .error error reached => .error error reached

/-- The register events mark visibility in the closed import registry, not
publication of the child on the parent. Cleanup discards both live entries
but retains the observation of the executed prefix. -/
def Plan.initialize (plan : Plan) : EStateM.Result Error Reached Unit :=
  let parent := plan.parentWrites.foldl (fun (state : Reached) (name, value) => state.bind .parent name value)
    { parent := some [], trace := [.register .parent] }
  let started := { (parent.record (.register .child)) with child := some [] }
  match runChild started plan.child with
  | .error error reached =>
    let removed := (reached.record (.remove .child)).record (.remove .parent)
    .error error { removed with child := none, parent := none }
  | .ok () reached =>
    let exported := reached.bind .child plan.exportName plan.exportValue
    let published := { (exported.record .publishChild) with published := true }
    match published.child.bind (·.lookup plan.exportName) with
    | none => .error .invalidState published
    | some value =>
      let loaded := (published.record (.readChild plan.exportName value)).bind .parent plan.target value
      if !plan.assertResult then .ok () loaded
      else
        let checked := loaded.record (.check .parent plan.target plan.exportValue)
        if checked.parent.bind (·.lookup plan.target) == some plan.exportValue then .ok () checked
        else .error .invalidState checked

end Silmaril.Languages.Python.Core.Closure.ColdPackage
