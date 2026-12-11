module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Formals
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

/-! # Opening and closing the written operand of a Lem template -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings
open Core Elaboration Expression
open Directives.Linker.Field (Input)

/-- Open just the binding's wrappers. A result annotation is checked inside
the corresponding binders. The nearest formal has de Bruijn index zero. -/
inductive Opening (ns : Namespace) (ps : List String) (operand : Surface.ExprNode) :
    Input ps.length → Surface.ExprNode → Input ps.length → Type where
  | here {i} : Opening ns ps operand i operand i
  | typed {i e ty j} : Annotation.Fits ns ps ty i.result → Opening ns ps operand i e.val j →
      Opening ns ps operand i (.typed e ty) j
  | lam {ls Γ p rest x e a b j} : distinct (p :: rest) → DomainIn ns ps p x a →
      Opening ns ps operand ⟨x :: ls, Γ.push a, b⟩ (curry rest e).val j →
      Opening ns ps operand ⟨ls, Γ, .arr a b⟩ (.lambda (p :: rest) e) j

variable {ns : Namespace} {ps : List String} {src e : Surface.ExprNode}
  {i j : Input ps.length} {F : Fragment} {get : Lookup F} {X : Forms ps}

def Opening.tree {i j : Input ps.length} {e : Surface.ExprNode} : Opening ns ps src i e j →
    Tree get ns ps X j.locals j.ctx src j.result → Tree get ns ps X i.locals i.ctx e i.result
  | .here, b => b
  | .typed h sub, b => .typed h (sub.tree b)
  | .lam ok h sub, b => .lam ok h (sub.tree b)

/-- Abstraction over the original formals, independent of a saved term. -/
def Opening.close {D : TypeModel} {δ : TyEnv ps.length} {i j : Input ps.length} {e : Surface.ExprNode} : Opening ns ps src i e j →
    (Env δ j.ctx → Val δ j.result) → Env δ i.ctx → Val δ i.result
  | .here, b, ρ => b ρ
  | .typed _ sub, b, ρ => sub.close b ρ
  | .lam _ _ sub, b, ρ => fun x => sub.close b (ρ.push x)

theorem Opening.denote {D : TypeModel} (a : Opening ns ps src i e j)
    (b : Tree get ns ps X j.locals j.ctx src j.result) (M : Model F)
    (δ : TyEnv ps.length) (h : Handler X (Site.Value δ)) :
    (a.tree b).denote M δ h = a.close (b.denote M δ h) := by
  induction a with
  | here => rfl
  | typed _ _ ih => exact ih b
  | lam _ _ _ ih => simp only [tree, Tree.denote, close, ih]; rfl

theorem Opening.meets {w : World} (a : Opening ns ps src i e j)
    (b : Tree w.lookup ns ps X j.locals j.ctx src j.result)
    (code : Handler X (Site.Code w.frag)) (ok : Condition X w.frag) :
    (a.tree b).Meets code ok ↔ b.Meets code ok := by
  induction a with
  | here => rfl
  | typed _ _ ih | lam _ _ _ ih => exact ih b

end Silmaril.Logic.Lem.Reconstruction.Language.Settings
