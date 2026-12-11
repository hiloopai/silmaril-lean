module

public import Silmaril.Logic.Lem.Directives.Family.Sites
public import Silmaril.Logic.Lem.Directives.Family.Model
public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Defs

/-! # Competing explicit constructor families for a Lem match column -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family.Priority
open Core Elaboration
open CrossTarget.Scheduled (Site)

structure Request where
  path : Surface.Path
  key : Key
  arity : Nat

def Request.signature (x : Request) := (x.key, x.arity)

/-- Preserve order, repeated heads and the written number of arguments.
Wildcards make no request. Nested arguments are checked by the pattern resolver. -/
inductive Heads (ns : Namespace) (names : List String) : List Surface.Pattern → List Request → Prop where
  | nil : Heads ns names [] []
  | wild {l ps ks} : Heads ns names ps ks → Heads ns names (⟨l, .wild⟩ :: ps) ks
  | app {l p args ps k ks} : (p.rest = [] → p.root.val ∉ names) →
      Linker.Address ns .function p k → Heads ns names ps ks →
      Heads ns names (⟨l, .app p args⟩ :: ps) (⟨p, k, args.length⟩ :: ks)

structure Column (ns : Namespace) (names : List String) (ty : Surface.Path) (ps : List Surface.Pattern) where
  key : Key
  subject : Linker.Address ns .ty ty key
  resolution : Linker.address ns .ty ty = .ok ⟨key, subject⟩
  requests : List Request
  heads : Heads ns names ps requests
  nonempty : requests ≠ []

variable {ns : Namespace} {names : List String} {ty : Surface.Path} {ps : List Surface.Pattern} {z : World}
    (c : Column ns names ty ps) (t : Surface.Target)

/-- An incomplete explicit family still disables the datatype default.
An unresolved registration must never reveal an older match. -/
inductive Status where
  | other | incomplete | eligible | unresolved
  deriving DecidableEq, Repr

def inspect (ns' : Namespace) : Surface.DeclNode → Status
  | .directive (.patternMatch ts _ id _ xs _) =>
    if !selected t ts then .other else
    match Linker.address ns' .ty id with
    | .error _ => .unresolved
    | .ok k =>
      if k.val ≠ c.key then .other else
      match xs.mapM (fun p => (Linker.address ns' .function p).map Subtype.val) with
      | .error _ => .unresolved
      | .ok keys => if c.requests.map Request.key ⊆ keys then .eligible else .incomplete
  | _ => .other

def status (a : Site z) := inspect c t a.scope.visible a.decl.val

def Status.stops (s : Status) : Bool := decide (s = .eligible ∨ s = .unresolved)

/-- Input is in registration order. A backend may compile a match
after seeing registrations later than the match itself. -/
def latest (hist : List (Site z)) : Option (Site z) :=
  hist.reverse.find? (fun a => (status c t a).stops)

/-- Permission to consult a datatype family supplies no such family. -/
def permitsDefault (hist : List (Site z)) : Bool :=
  hist.all fun a => decide (status c t a = .other)

def signatures {F get s d} (q : Checked (F := F) t get s d) : List (Key × Nat) :=
  List.ofFn fun i => ((q.members i).key, q.layout.count i)

/-- Lexical recognition precedes backend selection. Each head must
already be a constructor or a member of a checked explicit family.
Different heads may have different witnesses. -/
def Recognized (prior : List (Site z)) : Prop :=
  ∀ r ∈ c.requests, ns.constructorAt (components r.path) = some r.key ∨
    ∃ a ∈ prior, ∃ q, checkSite t a = .ok q ∧ q.key = c.key ∧ r.signature ∈ signatures t q

/-- Check the winning declaration at its original cut. Never consult
the final spelling table for the constructors or the eliminator. -/
structure Winner (hist : List (Site z)) where
  site : Site z
  first : latest c t hist = some site
  eligible : status c t site = .eligible
  checked : Checked t site.before.lookup site.scope.visible site.decl.val
  exactCheck : checkSite t site = .ok checked
  subject : checked.key = c.key
  members : c.requests.map Request.signature ⊆ signatures t checked

end Silmaril.Logic.Lem.Directives.Family.Priority
