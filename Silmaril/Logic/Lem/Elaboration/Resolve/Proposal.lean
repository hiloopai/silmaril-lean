module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Check

/-! # Scheme proposals from resolved expressions and checked literal symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- Require a closed, monomorphic reference justified for this exact
source node. Its type instance needs no additional constraints. -/
def Synth.monoRef {w : World} {ns : Namespace} {e : Surface.ExprNode} :
    Synth w ns [] [] Fin.elim0 e →
      Option {r : Ref w.frag 0 // r.scheme.arity = 0 ∧ Lowers w ns [] [] Fin.elim0 e r.type (.global r)}
  | ⟨_, .global r, h⟩ => if hs : r.scheme.arity = 0 then some ⟨r, hs, h⟩ else none
  | _ => none

/-- Keep ordinary resolution for every supported subtree. Across application
and lambda nodes we may also use monomorphic globals supplied by the
literal checker. This tree is an input to generalization only. In
particular it cannot establish `Resolved` or `Lowers` for the original
expression. -/
def literalProposal (w : World) (ns : Namespace) (atom : Surface.Expr → Option (Entry w.frag)) :
    Nat → (ls : List String) → Surface.Expr → Option (Inference.Expr w.frag ls.length)
  | 0, _, _ => none
  | k+1, ls, e => do
    if let some u := resolveExpr w ns (k+1) ls e then return u.val
    let go := literalProposal w ns atom k ls
    match e.val with
    | .lit _ =>
      let ⟨s, c⟩ ← atom e
      guard (s.arity == 0)
      return .global c
    | .paren x | .block x => go x
    | .app f x => return .app (← go f) (← go x)
    | .binop l op r => go ⟨e.span, operatorApp l op r⟩
    | .lambda (p :: rest) body =>
      let (x, none) ← simple p | none
      guard (distinct (p :: rest) ∧ ns.constructorAt [x.val] = none)
      return .lam (← literalProposal w ns atom k (x.val :: ls) (curry rest body))
    | _ => none

end Silmaril.Logic.Lem.Elaboration
