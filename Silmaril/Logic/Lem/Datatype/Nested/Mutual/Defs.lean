module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Model

/-! # Positive substitutions within a simultaneous datatype group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual
open Core Positive.Branching

/-- All members share the header's parameter count. Each application
supplies an independent positive expression at each ordered position. -/
inductive Shape (H : Header) where
  | var (k : Fin H.params)
  | app (i : H.Index) (xs : Fin H.params → Shape H)

variable {H : Header}

namespace Shape
abbrev Sub (H : Header) := Fin H.params → Shape H
abbrev root (i : H.Index) := app i var

def sub (σ : Sub H) : Shape H → Shape H
  | var k => σ k
  | app i xs => app i fun k => sub σ (xs k)

theorem sub_id (e : Shape H) : sub var e = e := by
  induction e with
  | var => rfl
  | app i _ ih => exact congrArg (app i) (funext ih)

theorem assoc (σ τ : Sub H) (e : Shape H) :
    sub σ (sub τ e) = sub (fun k => sub σ (τ k)) e := by
  induction e with
  | var => rfl
  | app i _ ih => exact congrArg (app i) (funext ih)

def type (ν : Sizes H.lengths) : Shape H → Ty H.params
  | var k => .param k
  | app i xs => .named (H.head i) ν fun k => type ν (xs k)

def template : Shape H → Template H.params H.lengths
  | var k => .param k
  | app i xs => .named (H.head i) NumExpr.var (fun k => (xs k).template)

theorem erase_template (ν : Sizes H.lengths) (e : Shape H) : e.template.erase ν = e.type ν := by
  induction e with
  | var => rfl
  | app i xs ih => exact congrArg (Ty.named (H.head i) ν) (funext ih)

def recipe : Shape H → Field H
  | var k => .atom ⟨.param k, trivial⟩
  | app i _ => .member i
end Shape

def nested : Description where
  code H _ s := {e : Shape H // e.recipe = s}
  ty ν _ e := e.val.type ν
  template e := e.val.template
  erased e ν := e.val.erase_template ν
  admits H := H.lengths == 0

variable {G : Group H} (L : Labels G nested)
abbrev slot (i : H.Index) (c : G.Tag i) (j : G.Slot i c) := (L.slot i c j).val

/-- The index changes by simultaneous substitution. Only smaller
subtrees are used in recursion, regardless of the size of that index. -/
inductive Tree (V : Fin H.params → Type) : Shape H → Type where
  | leaf (k : Fin H.params) (v : V k) : Tree V (.var k)
  | node (i : H.Index) (xs : Shape.Sub H) (c : G.Tag i)
      (kids : (j : G.Slot i c) → Tree V (Shape.sub xs (slot L i c j))) : Tree V (.app i xs)

namespace Tree
variable {L} {V W : Fin H.params → Type}

def leafEquiv (k : Fin H.params) : Tree L V (.var k) ≃ V k where
  toFun | .leaf _ x => x
  invFun := .leaf k
  left_inv := by intro t; cases t; rfl
  right_inv _ := rfl

def nodeEquiv (i : H.Index) (xs : Shape.Sub H) :
    Tree L V (.app i xs) ≃ Σ c : G.Tag i, (j : G.Slot i c) → Tree L V (Shape.sub xs (slot L i c j)) where
  toFun | .node _ _ c ys => ⟨c, ys⟩
  invFun p := .node i xs p.1 p.2
  left_inv := by intro t; cases t; rfl
  right_inv _ := rfl

variable (σ : Shape.Sub H) (f : ∀ k, W k ≃ Tree L V (σ k))

def join : {e : Shape H} → Tree L W e → Tree L V (Shape.sub σ e)
  | _, .leaf k v => f k v
  | _, .node i xs c ys => .node i _ c fun j => Shape.assoc σ xs _ ▸ join (ys j)

/-- Stop at a variable of the *outer* expression, even when its
replacement is itself an application. -/
def cut : (e : Shape H) → {s : Shape H} → (t : Tree L V s) → s = Shape.sub σ e → Tree L W e
  | .var k, _, t, h => .leaf k ((f k).symm (Eq.ndrec (motive := Tree L V) t h))
  | .app i xs, _, .node .(i) .(fun k => Shape.sub σ (xs k)) c ys, rfl =>
    .node i xs c fun j => cut _ (ys j) (Shape.assoc σ xs _).symm
termination_by structural _ _ t _ => t

end Tree
end Silmaril.Logic.Lem.Datatype.Nested.Mutual
