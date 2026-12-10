module

public import Silmaril.Logic.Lem.Numeric.Adapter.Resolve

/-! # Generalization from explicitly annotated numeric arguments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration (Frame Namespace Key Check)

def lengthVars : Surface.LengthNode → List String
  | .const _ => []
  | .var x => [x]
  | .paren x => lengthVars x.val
  | .plus a b | .times a b => lengthVars a.val ++ lengthVars b.val

mutual

/-- Names in source order. Numeric and ordinary binders are disjoint. -/
def typeVars (sp : Surface.Span) : Surface.TypeNode → List Surface.Param
  | .var x => [.ty ⟨sp, x⟩]
  | .length x => (lengthVars x.val).map fun y => .length ⟨x.span, y⟩
  | .paren x => typeVars x.span x.val
  | .arrow a b => typeVars a.span a.val ++ typeVars b.span b.val
  | .tuple ts | .app _ ts => argsVars ts
  | .wild | .backend .. => []

def argsVars : List Surface.Ty → List Surface.Param
  | [] => []
  | t :: ts => typeVars t.span t.val ++ argsVars ts

end

def annotations : Surface.ExprNode → List Surface.Ty
  | .lambda ps e =>
    (ps.filterMap fun p => (Elaboration.simple p).bind Prod.snd) ++ annotations e.val
  | .typed _ t => [t]
  | .paren e | .block e => annotations e.val
  | _ => []

def freeParams (rhs : Surface.Expr) : Source.Params :=
  let ps := Source.partition (argsVars (annotations rhs.val))
  ⟨ps.types.eraseDups, ps.sizes.eraseDups⟩

/-- Synthesize a candidate without a result hint or assumed bounds. The
installer rechecks the original expression against the generalized scheme. -/
def infer (w : Frame) (families : Key → Option (Family w.frag)) (ns : Namespace)
    (rhs : Surface.Expr) (fuel : Nat) :
    Check {s : Source.Signature // s.params = freeParams rhs ∧ s.scheme.ranges = []} := do
  let ps := freeParams rhs
  -- Synthesis uses only the parameter lists and ranges of this context.
  let env : Source.Signature := ⟨ps, [], .bool⟩
  let ⟨a, _⟩ ← Source.synthIn (resolve w families ns env) fuel [] rhs {}
  return ⟨⟨ps, [], a⟩, rfl, rfl⟩

end Silmaril.Logic.Lem.Numeric.Adapter
