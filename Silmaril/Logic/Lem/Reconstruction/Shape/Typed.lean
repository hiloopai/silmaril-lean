module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Defs

/-! # Extrinsic typing with source tuple boundaries -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape
open Core Elaboration
open Elaboration.Shape (Locals TypeOf)

/-- Independent of any fragment, translation or runtime. Only the
key, plain scheme and grouping of a global name are needed. -/
inductive Typed (known : Elaboration.Key → Core.Scheme → Prop) (keys : Schemes)
    (ns : Namespace) (ps : List String) {X : Expression.Forms ps} (R : Rule X) :
    (ls : List String) → (Γ : Ctx ps.length ls.length) → Locals Γ →
    Surface.ExprNode → {a : Ty ps.length} → TupleShape.Key a → Prop where
  | form {ls Γ δ e a n k} {qs : Fin n → Expression.Site ps}
      (op : X ⟨ls, Γ, e, a⟩ qs) (ks : ∀ i, Keys (qs i)) : R op (δ, k) ks →
      (∀ i, Typed known keys ns ps R (qs i).locals (qs i).ctx (ks i).1 (qs i).node (ks i).2) →
      Typed known keys ns ps R ls Γ δ e k
  | var {ls Γ δ p i k} : p.rest = [] → ls.finIdxOf? p.root.val = some i → δ.get i = some k →
      Typed known keys ns ps R ls Γ δ (.ident p) k
  | global {ls Γ δ p name s} (args : Fin s.arity → Ty ps.length) {k} :
      ls.finIdxOf? p.root.val = none → ns.Resolves (components p) name → known name s →
      Instance keys name s args k → Typed known keys ns ps R ls Γ δ (.ident p) k
  | bool {ls Γ δ b} : Typed known keys ns ps R ls Γ δ (.lit (.bool b)) boolean
  | paren {ls Γ δ e a} {k : TupleShape.Key a} : Typed known keys ns ps R ls Γ δ e.val k →
      Typed known keys ns ps R ls Γ δ (.paren e) k
  | block {ls Γ δ e a} {k : TupleShape.Key a} : Typed known keys ns ps R ls Γ δ e.val k →
      Typed known keys ns ps R ls Γ δ (.block e) k
  | typed {ls Γ δ e t a} {k : TupleShape.Key a} : TypeOf ns ps t.val k.val →
      Typed known keys ns ps R ls Γ δ e.val k → Typed known keys ns ps R ls Γ δ (.typed e t) k
  | app {ls Γ δ f x a b} {d : TupleShape.Key a} {k : TupleShape.Key b} :
      Typed known keys ns ps R ls Γ δ f.val (arrow d k) → Typed known keys ns ps R ls Γ δ x.val d →
      Typed known keys ns ps R ls Γ δ (.app f x) k
  | binop {ls Γ δ l op r a} {k : TupleShape.Key a} :
      Typed known keys ns ps R ls Γ δ (operatorApp l op r) k →
      Typed known keys ns ps R ls Γ δ (.binop l op r) k
  | cons {ls Γ δ h t a} {k : TupleShape.Key a} :
      Typed known keys ns ps R ls Γ δ (operatorApp h ⟨h.span, "::"⟩ t) k →
      Typed known keys ns ps R ls Γ δ (.cons h t) k
  | lam {ls Γ δ p rest x e a b} {d : TupleShape.Key a} {k : TupleShape.Key b} :
      distinct (p :: rest) → DomainIn ns ps p x a → Binder ns ps p d.val →
      Typed known keys ns ps R (x :: ls) (Γ.push a) (δ.push a (some d)) (curry rest e).val k →
      Typed known keys ns ps R ls Γ δ (.lambda (p :: rest) e) (arrow d k)
  | letIn {ls Γ δ binding x rhs e a b} {d : TupleShape.Key a} {k : TupleShape.Key b} :
      bindingRhs binding = some (x, rhs) → Typed known keys ns ps R ls Γ δ rhs.val d →
      Typed known keys ns ps R (x.val :: ls) (Γ.push a) (δ.push a (some d)) e.val k →
      Typed known keys ns ps R ls Γ δ (.letIn binding e) k
  | ite {ls Γ δ c t f a} {k : TupleShape.Key a} : Typed known keys ns ps R ls Γ δ c.val boolean →
      Typed known keys ns ps R ls Γ δ t.val k → Typed known keys ns ps R ls Γ δ f.val k →
      Typed known keys ns ps R ls Γ δ (.ite c t f) k
  | pair {ls Γ δ l r a b} {x : TupleShape.Key a} {y : TupleShape.Key b} :
      Typed known keys ns ps R ls Γ δ l.val x → Typed known keys ns ps R ls Γ δ r.val y →
      Typed known keys ns ps R ls Γ δ (.tuple [l, r]) (Shape.pair x y)
  | tuple {ls Γ δ l m r xs a b k} {x : TupleShape.Key a} {y : TupleShape.Key b} :
      More (xs.length + 2) x y k → Typed known keys ns ps R ls Γ δ l.val x →
      Typed known keys ns ps R ls Γ δ (.tuple (m :: r :: xs)) y →
      Typed known keys ns ps R ls Γ δ (.tuple (l :: m :: r :: xs)) k
  | nil {ls Γ δ a} {x : TupleShape.Key a} : Typed known keys ns ps R ls Γ δ (.list []) (Shape.list x)
  | list {ls Γ δ h ts a} {x : TupleShape.Key a} : Typed known keys ns ps R ls Γ δ h.val x →
      Typed known keys ns ps R ls Γ δ (.list ts) (Shape.list x) →
      Typed known keys ns ps R ls Γ δ (.list (h :: ts)) (Shape.list x)

end Silmaril.Logic.Lem.Reconstruction.Shape
