module

public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Scope.Defs

/-! # Deliver grouping to the composed checker of each original RHS -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Keys

open Core (Ty Ctx)
open Elaboration

structure Context (w : World) (ns : Namespace) (ps : List String) where
  go : RecurKeys w ns ps
  names : List String
  ctx : Ctx ps.length names.length
  keys : Shape.Locals ctx
  expected : Option (Ty ps.length)

variable {w : World} {ns : Namespace} {ps : List String} {obs : @Observations w.types}
  (c : Context w ns ps) (R : @Resolver w.types obs _ w.runtime ps.length)

/-- A bare nullary constructor introduces no name. A preceding local
with that spelling shadows the constructor in the resolver. -/
def Context.binder (x : Surface.Name) : Bool :=
  letI := w.types
  letI := obs
  c.names.contains x.val || !(R.head? ⟨x, []⟩).any (·.arity == 0)

def Context.body (g result : Option (Ty ps.length)) (p : Surface.Pattern) : Recur w ns ps :=
  fun xs Γ rhs hint => do
    let ks ← read ns ps (c.binder R) (p.span.stop.offset + rhs.span.stop.offset + 1) p g
    c.go xs Γ (ks.extend (ls := c.names) c.keys xs Γ) rhs hint result

def Context.inputKey (src : Surface.Expr) (a : Ty ps.length) :=
  Shape.readNode w ns ps c.names c.ctx c.keys (src.span.stop.offset + 1) src.val a

/-- The list adapter can check a literal at an expected Core type.
With multiple elements that does not establish a common source group.
Even an annotated row must not conceal a heterogeneous list. -/
def checkUnknown : Surface.Expr → Check Unit
  | ⟨_, .paren e⟩ | ⟨_, .block e⟩ | ⟨_, .typed e _⟩ => checkUnknown e
  | ⟨s, .list (_ :: _ :: _)⟩ => reject s "cannot establish a common list element grouping"
  | _ => .ok ()
termination_by e => sizeOf e

def Context.input (src : Surface.Expr) (a : Ty ps.length) : Surface.Pattern → Recur w ns ps :=
  match c.inputKey src a with
  | some k => c.body R (some k.val.val) c.expected
  -- A pattern annotation cannot certify an ambiguous scrutinee.
  | none => fun _ xs Γ rhs hint => do
    checkUnknown src
    c.go xs Γ (c.keys.forward (ls := c.names) xs Γ) rhs hint c.expected

/-- Consume one arrow per parameter. The last domain may itself be a
tuple. Multiple curried parameters use the same synthetic flat group
as `Expression.params`. -/
def arrows {n : Nat} : Nat → Ty n → Option (List (Ty n) × Ty n)
  | 0, b => some ([], b)
  | k+1, .arr a b => (arrows k b).map fun (xs, r) => (a :: xs, r)
  | _, _ => none

def Context.parameters (count : Nat) (a : Ty ps.length) : Surface.Pattern → Recur w ns ps :=
  match c.expected.bind (arrows count) with
  | none => c.body R none none
  | some (args, result) =>
    let domain := match args with
      | [t] => t
      | ts => TupleShape.tuple ts
    match Shape.keyAt a domain with
    | some k => c.body R (some k.val) (some result)
    | none => fun p _ _ _ _ => reject p.span "inconsistent pattern parameter type"

end Silmaril.Logic.Lem.Pattern.Linker.Keys
