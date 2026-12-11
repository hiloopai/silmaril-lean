module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Lowering

/-! # Application of an installed source rule in its original frame -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression
open Core Elaboration

variable {ps ls : List String} {w : World} {ns : Namespace}

def site {F} (c : Premise F ps) : Site ps := ⟨c.locals, c.ctx, c.node, c.type⟩

/-- These are exactly the two extension cases of Elaboration.Lowers.
A step exposes every child with its original position, scope and type. -/
inductive Installed (w : World) (ns : Namespace) (ps : List String) :
    Site ps → {n : Nat} → (Fin n → Site ps) → Type 1 where
  | atom {ls Γ e a} (u : World) (f : Extension u w) (r : Rules) (b : Term u.frag Γ a) :
      u.rules = some r → r.expression u.frame ns ps ls Γ e a b →
      Installed w ns ps ⟨ls, Γ, e, a⟩ Fin.elim0
  | step {ls Γ e a} (u : World) (f : Extension u w) (r : Rules) (b : Term u.frag Γ a)
      (cs : List (Premise u.frag ps)) :
      u.rules = some r → r.step u.frame ns ps ls Γ e a b cs →
      Installed w ns ps ⟨ls, Γ, e, a⟩ (fun i => site (cs.get i))

def Installed.code : Handler (Installed w ns ps) (Site.Code w.frag)
  | _, _, _, .atom _ f _ b .., _ | _, _, _, .step _ f _ b .., _ => b.map f.hom

/-- Matching types is insufficient. A step inspected these exact child
terms before the world was extended. -/
def Installed.matches : Condition (Installed w ns ps) w.frag
  | _, _, _, .atom .., _ => True
  | _, _, _, .step _ f _ _ cs .., children => ∀ i, children i = (cs.get i).term.map f.hom

/-- Default interpretation of an adapter boundary. Independent semantics
for a specific form can replace it via Realizes. -/
def Installed.interpret [TypeModel] (M : Model w.frag) (δ : TyEnv ps.length) :
    Handler (Installed w ns ps) (Site.Value δ)
  | _, _, _, .atom _ f _ b .., _ | _, _, _, .step _ f _ b .., _ => b.eval (M.reduct f.hom) δ

abbrev Derivation (w : World) (ns : Namespace) (ps : List String) :=
  Tree w.lookup ns ps (Installed w ns ps)

variable {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

def Derivation.Valid (u : Derivation w ns ps ls Γ e a) : Prop :=
  u.Meets Installed.code Installed.matches

/-- The source derivation retains even the children of adapter steps.
The second projection concerns the linked term with explicit instances. -/
def Represents (w : World) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode) (a : Ty ps.length)
    (l : Linked w.frag ps.length ls.length) : Prop :=
  ∃ u : Derivation w ns ps ls Γ e a, Derivation.Valid u ∧ (u.emit Installed.code).erase = l

end Silmaril.Logic.Lem.Reconstruction.Expression
