module

public import Silmaril.Logic.Lem.Elaboration.Expression.Defs

/-! # Depth allowances from the syntax of ordinary expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read
open Elaboration Surface

mutual
def typeDepth : TypeNode → Nat
  | .app _ xs | .tuple xs => typeDepths xs + 1
  | .paren ⟨_, a⟩ => typeDepth a + 1
  | .arrow ⟨_, a⟩ ⟨_, b⟩ => max (typeDepth a) (typeDepth b) + 1
  | _ => 1

def typeDepths : List Surface.Ty → Nat
  | [] => 0
  | ⟨_, a⟩ :: xs => max (typeDepth a) (typeDepths xs) + 1
end

def annotationDepth : Option Surface.Ty → Nat → Nat
  | none, k => k
  | some t, k => max (typeDepth t.val) (k+1)

def parameterType (p : Pattern) := (simple p).bind Prod.snd

def parametersDepth (ps : List Pattern) (k : Nat) :=
  ps.foldr (fun p body => max (annotationDepth (parameterType p) 0) (body+1)) k

def bindingDepth (head : BindingHead) (ann : Option Surface.Ty) (k : Nat) : Nat :=
  let body := annotationDepth ann k
  match head with
  | .value p => annotationDepth (parameterType p) body
  | .function _ ps => parametersDepth ps body

mutual
/-- Budget for one path of ordinary rules. Charge for implicit currying,
annotations, infix applications and right-nested pairs and lists. An
extension with synthetic premises must supply its own limit. -/
def depth : ExprNode → Nat
  | .app ⟨_, x⟩ ⟨_, y⟩ => max (depth x) (depth y) + 1
  | .binop ⟨_, x⟩ _ ⟨_, y⟩ | .cons ⟨_, x⟩ ⟨_, y⟩ => max (depth x) (depth y) + 3
  | .paren ⟨_, e⟩ | .block ⟨_, e⟩ => depth e + 1
  | .typed ⟨_, e⟩ t => annotationDepth (some t) (depth e)
  | .lambda ps ⟨_, e⟩ => parametersDepth ps (depth e)
  | .letIn ⟨h, a, ⟨_, r⟩⟩ ⟨_, e⟩ => max (bindingDepth h a (depth r)) (depth e) + 1
  | .ite ⟨_, c⟩ ⟨_, x⟩ ⟨_, y⟩ => max (depth c) (max (depth x) (depth y)) + 1
  | .tuple xs | .list xs => spineDepth xs
  | _ => 1

def spineDepth : List Expr → Nat
  | [] => 1
  | ⟨_, x⟩ :: xs => max (depth x) (spineDepth xs) + 1
end

end Silmaril.Logic.Lem.Reconstruction.Expression.Read
