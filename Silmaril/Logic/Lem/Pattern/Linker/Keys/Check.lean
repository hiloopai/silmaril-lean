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
    let ks ← read w ns ps (c.binder R) (p.span.stop.offset + rhs.span.stop.offset + 1) p g
    c.go xs Γ (ks.extend (ls := c.names) c.keys xs Γ) rhs hint result

def Context.inputKey (src : Surface.Expr) (a : Ty ps.length) :=
  Shape.readNode w ns ps c.names c.ctx c.keys (src.span.stop.offset + 1) src.val a

def Context.input (src : Surface.Expr) (a : Ty ps.length) : Surface.Pattern → Recur w ns ps :=
  match c.inputKey src a with
  | some k => c.body R (some k.val.val) c.expected
  -- A pattern annotation cannot certify an ambiguous scrutinee.
  | none => fun _ _ _ _ _ => reject src.span "unknown tuple grouping on pattern input"

def Context.parameters (count : Nat) (a : Ty ps.length)
    (rows : List (Surface.Pattern × Surface.Expr)) : Surface.Pattern → Recur w ns ps :=
  match c.expected.bind (arrows count) with
  | none =>
    let input := rows.findSome? fun (p, rhs) =>
      let fuel := 4 * rhs.span.stop.offset + 1
      Shape.armDomain ns ps fuel a p <|> Shape.matchedDomain ns ps fuel a p rhs
    c.body R (input.map Subtype.val) none
  | some (args, result) =>
    let domain := match args with
      | [t] => t
      | ts => TupleShape.tuple ts
    match Shape.keyAt a domain with
    | some k => c.body R (some k.val) (some result)
    | none => fun p _ _ _ _ => reject p.span "inconsistent pattern parameter type"

end Silmaril.Logic.Lem.Pattern.Linker.Keys
