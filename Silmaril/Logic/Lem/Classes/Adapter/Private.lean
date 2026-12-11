module

public import Silmaril.Logic.Lem.Classes.Adapter.Context
public import Silmaril.Logic.Lem.Classes.Source.Prefix
public import Silmaril.Logic.Lem.Library.Adapter.Source

/-! # Retaining the constraints of type-only Lem symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (Key Namespace)

mutual

/-- Look through later directives and aliases to the original `val` at
the canonical key. Never resolve a class spelling in the caller's scope. -/
def constraintCount? (k : Key) : Namespace → Option Nat
  | .table _ _ ms syms =>
    syms.sources.findSome? (fun (key, d) => match d with
      | .spec x _ s => if key == k && k.getLast? == some x.val then some (Source.predicates s).length else none
      | _ => none) <|> moduleConstraintCount? k ms
termination_by structural ns => ns

def moduleConstraintCount? (k : Key) : List (String × Namespace) → Option Nat
  | [] => none
  | (_, ns) :: ms => constraintCount? k ns <|> moduleConstraintCount? k ms
termination_by structural ms => ms

end

/-- An unconstrained private symbol requires positive evidence of a
plain specification. A constrained one requires a separate typed note
from the declaring policy, even if the plain Core schemes coincide. -/
inductive PrivateSpec (ctx : Context) (ns : Namespace) (k : Key) (s : Scheme) : Qualified → Prop where
  | plain : constraintCount? k ns = some 0 → ctx.typeOnly.lookup k = none → PrivateSpec ctx ns k s ⟨s, []⟩
  | qualified (q : Qualified) : constraintCount? k ns = some q.needs.length → q.needs ≠ [] →
      ctx.typeOnly.lookup k = some q → q.plain = s → q.Valid → PrivateSpec ctx ns k s q

def Context.privateSpec (ctx : Context) (ns : Namespace) (k : Key) (s : Scheme) : Option Qualified :=
  match ctx.typeOnly.lookup k with
  | none => if constraintCount? k ns = some 0 then some ⟨s, []⟩ else none
  | some q =>
    letI := Library.Adapter.sameScheme
    if constraintCount? k ns = some q.needs.length ∧ q.needs ≠ [] ∧ q.plain = s ∧ q.Valid then some q
    else none

end Silmaril.Logic.Lem.Classes.Adapter
