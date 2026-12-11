module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Lowering

/-! # Combining source rules without choosing between overlapping interpretations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression
open Core Elaboration
variable {ps : List String} {X Y : Forms ps} {F : Fragment} {A : Site ps → Type}

def Forms.sum (X Y : Forms ps) : Forms ps := fun q {_} qs => X q qs ⊕ Y q qs

/-- Change the evidence at an extension node without changing its
source, its type or any child context. -/
abbrev Forms.Map (X Y : Forms ps) := ∀ {q n} {qs : Fin n → Site ps}, X q qs → Y q qs

def Forms.left : X.Map (X.sum Y) := fun x => .inl x
def Forms.right : Y.Map (X.sum Y) := fun y => .inr y

def Handler.sum (l : Handler X A) (r : Handler Y A) : Handler (X.sum Y) A :=
  fun tag cs => match tag with | .inl x => l x cs | .inr y => r y cs

def Condition.sum (l : Condition X F) (r : Condition Y F) : Condition (X.sum Y) F :=
  fun tag cs => match tag with | .inl x => l x cs | .inr y => r y cs

def Handler.pull (f : X.Map Y) (h : Handler Y A) : Handler X A := fun x => h (f x)
def Condition.pull (f : X.Map Y) (h : Condition Y F) : Condition X F := fun x => h (f x)

def Tree.mapForms {get : Lookup F} {ns : Namespace} (f : X.Map Y)
    {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    Tree get ns ps X ls Γ e a → Tree get ns ps Y ls Γ e a
  | .form op ts => .form (f op) (fun i => (ts i).mapForms f)
  | .var h i => .var h i
  | .global r h k l => .global r h k l
  | .bool => .bool
  | .paren t => .paren (t.mapForms f)
  | .block t => .block (t.mapForms f)
  | .typed h t => .typed h (t.mapForms f)
  | .binop t => .binop (t.mapForms f)
  | .cons t => .cons (t.mapForms f)
  | .lam h k t => .lam h k (t.mapForms f)
  | .app x y => .app (x.mapForms f) (y.mapForms f)
  | .letIn h x y => .letIn h (x.mapForms f) (y.mapForms f)
  | .pair x y => .pair (x.mapForms f) (y.mapForms f)
  | .tuple x y => .tuple (x.mapForms f) (y.mapForms f)
  | .nil => .nil
  | .list x y => .list (x.mapForms f) (y.mapForms f)
  | .ite x y z => .ite (x.mapForms f) (y.mapForms f) (z.mapForms f)

end Silmaril.Logic.Lem.Reconstruction.Expression
