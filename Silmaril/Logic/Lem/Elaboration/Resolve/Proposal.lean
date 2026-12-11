module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Check
public import Silmaril.Logic.Lem.Elaboration.Resolve.Restriction.Defs
public import Silmaril.Logic.Lem.Sugar.Source.Names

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

/-- Embed resolved names, checked scalar operands and intrinsic syntax
in a fragment used only by inference. The caller can supply a type
constraint for each kind of restricted predicate and an optional
set of constraints for set displays and images. An inner ascription
can use a private local of type `a → a` to require the child and result
to have type `a`. None of these proposals supplies a lowering rule. -/
def proposalTree {G : Fragment} (w : World) (ns : Namespace) (symbols : Hom w.frag G)
    (atom : Surface.Expr → Option (Entry w.frag))
    (predicate : (k : Restriction) → Option (G.Const k.scheme))
    (fuel : Nat) (ls : List String) (e : Surface.Expr)
    (image : Option (Restriction.PairImage.Ops G) := none)
    (ascription : (d : Nat) → Surface.Ty → Option (Fin d) := fun _ _ => none) :
    Option (Inference.Expr G ls.length) :=
  match fuel with
  | 0 => none
  | k+1 => do
    let recur := fun names src => proposalTree w ns symbols atom predicate k names src image ascription
    let go := recur ls
    match e.val with
    | .ident _ =>
      match (← resolveExpr w ns (k+1) ls e).val with
      | .var i => return .var i
      | .global c => return .global (symbols _ c)
      | _ => none
    | .lit (.bool b) => return .bool b
    | .lit _ =>
      let ⟨s, c⟩ ← atom e
      guard (s.arity == 0)
      return .global (symbols _ c)
    | .paren x | .block x => go x
    | .typed x t => return .app (.var (← ascription ls.length t)) (← go x)
    | .app f x => return .app (← go f) (← go x)
    | .binop l op r => go ⟨e.span, operatorApp l op r⟩
    | .cons l r => go ⟨e.span, operatorApp l ⟨l.span, "::"⟩ r⟩
    | .ite c t f =>
      return .app (.app (.app (.global (symbols _ (w.data _ .cond))) (← go c)) (← go t)) (← go f)
    | .tuple (l :: r :: xs) =>
      let parts ← (l :: r :: xs).mapM go
      let last ← parts.getLast?
      return parts.dropLast.foldr (fun x y => .app (.app (.global (symbols _ (w.data _ .pair))) x) y) last
    | .set xs =>
      guard (ns.typeAt ["set"] == some Sugar.Sets.head)
      let op ← image
      return .app (.global op.ofList) (← go ⟨e.span, .list xs⟩)
    | .list xs =>
      let parts ← xs.mapM go
      return parts.foldr (fun x ys => .app (.app (.global (symbols _ (w.lists _ .cons))) x) ys)
        (.global (symbols _ (w.lists _ .nil)))
    | .lambda (p :: rest) body =>
      -- Only a single flat pair here. A longer group still needs
      -- distinct simple names throughout. The source pattern is rechecked.
      if let some (x, y) := Restriction.PairImage.pairNames ns p then
        guard rest.isEmpty
        let op ← image
        return .app (.global op.uncurry) (.lam (.lam (← recur (y :: x :: ls) body)))
      let (x, none) ← simple p | none
      guard (rest.all fun q => (simple q).isSome)
      guard (distinct (p :: rest) ∧ ns.constructorAt [x.val] = none)
      return .lam (← recur (x.val :: ls) (curry rest body))
    | .letIn b body =>
      let (x, rhs) ← bindingRhs b
      guard (ns.constructorAt [x.val]).isNone
      return .letIn (← go rhs) (← recur (x.val :: ls) body)
    | .comprehension false elem bs pred =>
      let op ← image
      let gs ← Restriction.PairImage.read ns (Sugar.Source.setBinders ns ls elem bs)
      Restriction.PairImage.tree op recur pred elem ls gs
    | .quant all (b :: bs) body =>
      let (kind, x, domain) ← Restriction.read ns b
      let sym ← predicate kind
      let rest := if bs.isEmpty then body else ⟨e.span, .quant all bs body⟩
      return kind.hint sym (← go domain) (← recur (x.val :: ls) rest)
    | _ => none

/-- Use ordinary resolution whenever it succeeds. Where literals need
help, retain the original fragment and decline quantifier constraints. -/
def literalProposal (w : World) (ns : Namespace) (atom : Surface.Expr → Option (Entry w.frag))
    (fuel : Nat) (ls : List String) (e : Surface.Expr) : Option (Inference.Expr w.frag ls.length) :=
  match resolveExpr w ns fuel ls e with
  | some u => some u.val
  | none => proposalTree w ns (Hom.id _) atom (fun _ => none) fuel ls e

end Silmaril.Logic.Lem.Elaboration
