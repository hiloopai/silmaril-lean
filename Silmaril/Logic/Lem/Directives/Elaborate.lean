module

public import Silmaril.Logic.Lem.Directives.Process
public import Silmaril.Logic.Lem.Directives.Inline.Thms
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Connecting selected Lem templates to the file linker's typed bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives
open Elaboration

def arity {n : Nat} : Core.Ty n → Nat
  | .arr _ b => arity b + 1
  | _ => 0

/-- Resolver for the file linker's value/module fragment. A linker supporting
fields or nominal types can extend this callback in those namespaces. -/
def resolver (w : World) (ns : Namespace) : Resolver
  | .function, path => do
    -- Unlike an expression, every prefix component denotes a module.
    let x ← path.getLast?
    let m ← ns.moduleAt path.dropLast
    let k ← m.val.values.lookup x
    let e ← w.lookup k
    return ⟨k, arity e.1.body⟩
  | .mod, path => do
    let m ← ns.moduleAt path
    return ⟨m.val.identity, 0⟩
  | .field, _ | .ty, _ => none

/-- A printable form is never parsed as a Lem expression. Nested backend
quotations in replacements are rejected by `checkBody` as well. -/
def Template.source? (t : Template) : Option Surface.Expr :=
  match t.rhs with
  | .replacement ⟨_, .backend _⟩ | .operator .. | .special .. | .undefined => none
  | .replacement e => some (curry t.params e)

structure Template.Checked (t : Template) (w : World) (ns : Namespace) (sig : Signature) where
  expr : Surface.Expr
  source : t.source? = some expr
  checked : Elaboration.Checked w ns sig.params [] Fin.elim0 expr.val sig.result

/-- Check a template at the linked scheme, retaining the derivation of
lowering. Replacing an *existing* primitive additionally needs agreement. -/
def Template.check (t : Template) (span : Surface.Span) (fuel : Nat)
    (w : World) (ns : Namespace) (sig : Signature) : Check (t.Checked w ns sig) :=
  match h : t.source? with
  | some e => do return ⟨e, h, ← checkBody fuel w ns sig e⟩
  | none => reject span (if t.rhs matches .undefined then "undefined representation"
      else "foreign representation requires a checked interpretation")

/-- Check at the declaration site, before any later shadowing. -/
def Template.Checked.definitions {t : Template} {w : World} {ns : Namespace} {sig : Signature}
    (b : t.Checked w ns sig) : Core.Definitions w.frag (single sig.scheme) :=
  define b.checked.term

/-- An existing value, at precisely the scheme of the checked template.
The caller can insert `body.checked.term` in `Inline.Rules` at `symbol`. -/
structure Candidate (t : Template) (w : World) (ns : Namespace) (k : Key) (sig : Signature) where
  symbol : w.frag.Const sig.scheme
  identity : w.lookup k = some ⟨sig.scheme, symbol⟩
  body : t.Checked w ns sig

def Template.checkExisting (t : Template) (span : Surface.Span) (fuel : Nat)
    (w : World) (ns : Namespace) (k : Key) (sig : Signature) : Check (Candidate t w ns k sig) :=
  match h : w.lookup k with
  | none => reject span "no existing symbol at template identity"
  | some ⟨s, c⟩ =>
    if e : s = sig.scheme then do
      let body ← t.check span fuel w ns sig
      return ⟨e ▸ c, by cases e; exact h, body⟩
    else reject span "template scheme differs from declaration"

end Silmaril.Logic.Lem.Directives
