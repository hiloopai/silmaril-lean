module

public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Profiles

/-! # Reading a positive rule premise as one typed Lem expression -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Syntax
open Core Reconstruction.Expression
variable {w : Elaboration.World} {ps ls : List String} {m : Nat} {σ : Signature ps.length m}
  {c : Context w ps σ} {Γ : Ctx ps.length ls.length} {name : String} {xs : List Surface.Expr}

def Atom.sites (a : Atom c ls Γ name xs) (j : Fin (σ a.rel).arity) : Site ps :=
  ⟨ls, Γ, (xs.get (j.cast a.arity.symm)).val, (σ a.rel).types j⟩

def conjuncts (ls : List String) (Γ : Ctx ps.length ls.length) (l r : Surface.Expr) (i : Fin 2) : Site ps :=
  ⟨ls, Γ, if i.val = 0 then l.val else r.val, .bool⟩

/-- The new relation is a positive application with one child per
operand. Conjunction retains its resolution and both ordered children. -/
inductive PositiveForm (c : Context w ps σ) : Forms ps where
  | call {ls Γ e name xs} (sp : Spine e name xs) (a : Atom c ls Γ name xs) :
      PositiveForm c ⟨ls, Γ, e, .bool⟩ a.sites
  | both {ls Γ l op r} (token : op.val = "&&") (ok : Conjunction w c.visible) :
      PositiveForm c ⟨ls, Γ, .binop l op r, .bool⟩ (conjuncts ls Γ l r)

def forms (c : Context w ps σ) : Forms ps := Forms.sum (Installed w c.visible ps) (PositiveForm c)

/-- Only recursive calls and split conjunctions add forms. Ordinary
tests and arguments retain all children of their installed expression trees. -/
def Premise.tree : {e : Surface.ExprNode} → Premise c ls Γ e →
    Tree w.lookup c.visible ps (forms c) ls Γ e .bool
  | _, .test t => t.tree.mapForms Forms.left
  | _, .call sp a => .form (.inr (.call sp a)) (fun i => (a.args i).tree.mapForms Forms.left)
  | _, .both op ok p q => .form (.inr (.both op ok)) (Fin.cons p.tree (Fin.cons q.tree (fun i => i.elim0)))
  | _, .paren p => .paren p.tree
  | _, .block p => .block p.tree

variable {T : TypeModel} (δ : TyEnv ps.length)

/-- The candidate need not be closed under the rules. -/
def PositiveForm.interpret (X : Fact T σ δ → Bool) : Handler (PositiveForm c) (Site.Value δ)
  | _, _, _, .call _ a, children, ρ => X ⟨a.rel, fun j => children j ρ⟩
  | _, _, _, .both .., children, ρ => children 0 ρ && children 1 ρ

def interpret (h : Meaning (T := T) c δ) (X : Fact T σ δ → Bool) : Handler (forms c) (Site.Value δ) :=
  Handler.sum h (PositiveForm.interpret δ X)

end Silmaril.Logic.Lem.Indreln.Source.Syntax
