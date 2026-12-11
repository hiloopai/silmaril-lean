module

public import Silmaril.Logic.Lem.Indreln.Source.Expression.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Search.Defs

/-! # Check name exclusion before delegating to the file's expression rules -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source

open Elaboration (Check reject operatorApp)

def ordinary (ban : List String) : Nat → (e : Surface.Expr) → Check (PLift (Ordinary ban e.val))
  | 0, e => reject e.span "rule expression depth exhausted"
  | n+1, ⟨span, node⟩ =>
    let go := ordinary ban n
    match node with
    | .ident p =>
      if h : p.root.val ∉ ban then .ok ⟨.ident h⟩
      else reject span ("forbidden relation or generated name " ++ p.root.val)
    | .field e _ => do return ⟨.field (← go e).down⟩
    | .cases (some e) arms => do
      let hs ← Generation.gather fun i => go (arms.get i).2
      return ⟨.cases (← go e).down (by
        intro a ha
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
        exact (hs i).down)⟩
    | .set xs => do
      let hs ← Generation.gather fun i => go (xs.get i)
      return ⟨.set (by
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
        exact (hs i).down)⟩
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
