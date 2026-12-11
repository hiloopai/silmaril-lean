module

public import Silmaril.Logic.Lem.Indreln.Source.Expression.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Search.Defs

/-! # Check name exclusion before delegating to the file's expression rules -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source

open Elaboration (Check reject operatorApp)

def ordinaryChildren {ban : List String} (go : (e : Surface.Expr) → Check (PLift (Ordinary ban e.val)))
    (xs : List Surface.Expr) : Check (PLift (∀ e ∈ xs, Ordinary ban e.val)) := do
  let hs ← Generation.gather fun i => go (xs.get i)
  return ⟨by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    exact (hs i).down⟩

def ordinary (ban : List String) : Nat → (e : Surface.Expr) → Check (PLift (Ordinary ban e.val))
  | 0, e => reject e.span "rule expression depth exhausted"
  | n+1, ⟨span, node⟩ =>
    let go := ordinary ban n
    match node with
    | .ident p =>
      if h : p.root.val ∉ ban then .ok ⟨.ident h⟩
      else reject span ("forbidden relation or generated name " ++ p.root.val)
    | .field e _ => do return ⟨.field (← go e).down⟩
    | .set xs => do return ⟨.set (← ordinaryChildren go xs).down⟩
    | .ite cond yes no => do
      return ⟨.ite (← ordinaryChildren go ([cond, yes, no])).down⟩
    | .record base fs => do
      return ⟨.record (← ordinaryChildren go (Tree.record base fs)).down⟩
    | .letIn binding body => do
      return ⟨.letIn (← ordinaryChildren go ([binding.body, body])).down⟩
    | .cases (some scrutinee) arms => do
      return ⟨.cases (← ordinaryChildren go (Tree.cases scrutinee arms)).down⟩
    | .comprehension false elem bs pred => do
      return ⟨.comprehension (← ordinaryChildren go (Tree.comprehension elem bs pred)).down⟩
    | .lit (.bool _) => .ok ⟨.bool⟩
    | .lit (.num ..) => .ok ⟨.num⟩
    | .lit (.str ..) => .ok ⟨.str⟩
    | .lambda _ e => do return ⟨.lambda (← go e).down⟩
    | .quant _ [.name _] e => do return ⟨.quant (← go e).down⟩
    | .paren e => do return ⟨.paren (← go e).down⟩
    | .block e => do return ⟨.block (← go e).down⟩
    | .app f x => do return ⟨.app (← go f).down (← go x).down⟩
    | .binop l op r => do return ⟨.binop (← go ⟨span, operatorApp l op r⟩).down⟩
    | .cons l r => do return ⟨.cons (← go ⟨span, operatorApp l ⟨l.span, "::"⟩ r⟩).down⟩
    | .list [] => .ok ⟨.nil⟩
    | .list (h :: xs) => do return ⟨.list (← go h).down (← go ⟨span, .list xs⟩).down⟩
    | .tuple [l, r] => do return ⟨.pair (← go l).down (← go r).down⟩
    | .tuple (l :: m :: r :: xs) => do
      return ⟨.tuple (← go l).down (← go ⟨span, .tuple (m :: r :: xs)⟩).down⟩
    | _ => reject span "unsupported rule expression"

end Silmaril.Logic.Lem.Indreln.Source
