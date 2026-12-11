module

public import Silmaril.Logic.Lem.Classes.Adapter.Reference

/-! # Propagate an ordinary receiver's grouping into a mixed lambda -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (World Namespace RecurKeys Check reject)
open Elaboration.Shape (Locals)
variable {w : World} {ctx : Context} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {a b : Ty ps.length}

def bareCallback : Surface.ExprNode → Bool
  | .lambda (p :: _) _ => (Elaboration.simple p matches some (_, none))
  | .paren ⟨_, e⟩ | .block ⟨_, e⟩ => bareCallback e
  | _ => false

/-- The original receiver and its operand agree on the entire domain,
including the grouping of the callback's own arguments. -/
structure Receiving (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (δ : Locals Γ) (f x : Surface.ExprNode) (a b : Ty ps.length) where
  input : TupleShape.Key a
  result : TupleShape.Key b
  head : Elaboration.Shape.Grouping (Link.view w (ctx.names w)) ns ps ls Γ δ f (.arr input.val result.val)
  arg : Inputs w ctx ns ps ls Γ δ x input

theorem Receiving.agrees {δ f x} (u : Receiving w ctx ns ps ls Γ δ f x a b) :
    DomainAgrees w ctx ns ps ls Γ δ f x a :=
  .inr ⟨u.input, u.result.val, u.arg, u.head⟩

/-- Preserve any independent key of the operand. Only if it is absent
try the original operand with the domain of the receiver. -/
def receiving (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (δ : Locals Γ) (fuel : Nat) (f x : Surface.Expr) (a b : Ty ps.length) :
    Check (Receiving w ctx ns ps ls Γ δ f.val x.val a b) := do
  let v := Link.view w (ctx.names w)
  let read := Elaboration.Shape.readNode v ns ps ls Γ δ fuel
  let some ⟨fn, hf⟩ := read f.val (.arr a b) | reject f.span "unknown receiving function grouping"
  let some ⟨(input, output), eq⟩ := KeyedReference.receiving fn | reject f.span "expected grouped arrow"
  let proposed := read x.val a <|> Elaboration.Shape.readExpected v ns ps ls Γ δ fuel x.val a (some input)
  let some ⟨k, hk⟩ := proposed | reject x.span "unknown tuple grouping in mixed application"
  if same : k = input then
    have h : Elaboration.Shape.Grouping v ns ps ls Γ δ f.val fn.val := hf
    return ⟨input, output, eq ▸ h, same ▸ hk⟩
  else reject x.span "conflicting tuple grouping in mixed application"

/-- A monomorphic ordinary head and a bare lambda in a mixed
application. Keep the mixed carrier constraints and recheck both
children through the active policy. Never retry a failed check. -/
def callbackApp (ctx : Context) (go : RecurKeys w ns ps) (δ : Locals Γ) (fuel : Nat)
    (f x : Surface.Expr) (hint : Option (Ty ps.length)) :
    Option (Check (Elaboration.Synth w ns ps ls Γ (.app f x))) := do
  guard (bareCallback x.val)
  let ⟨(_, []), _⟩ ← spine f.val | none
  let .arr (.arr d r) out ← Elaboration.Shape.headType w ns ps ls Γ fuel f.val | none
  guard (!TupleShape.clear d)
  let fn ← Elaboration.resolveExpr (Link.view w (ctx.names w)) ns fuel ls f
  guard (!usesOverload fn.val)
  let (a, b) ← mixedArrow w ns ps ls Γ ctx fuel f x hint
  guard (a == .arr d r && b == out)
  return do
    let u ← receiving w ctx ns ps ls Γ δ fuel f x a b
    let head ← Elaboration.requireType f.span (.arr a b)
      (← go ls Γ δ f (some (.arr a b)) (some (.arr u.input.val u.result.val)))
    let arg ← Elaboration.requireType x.span a (← go ls Γ δ x (some a) (some u.input.val))
    return ⟨b, .app head.term arg.term, .app head.lowers arg.lowers⟩

end Silmaril.Logic.Lem.Classes.Adapter
