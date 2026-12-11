module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
public import Silmaril.Logic.Lem.Elaboration.Shape.Pattern

/-! # Source type keys on original Lem expressions

A key retains the immediate components of every product. Global keys
are read at the canonical scheme *before* specialization. The ordinary
judgment imposes constraints on instantiations and unannotated binders.
It does not choose a witness when several instantiations fit.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape
open Core Elaboration Expression
open Elaboration.Shape (Locals TypeOf)

abbrev Schemes := (k : Elaboration.Key) → (s : Core.Scheme) → Option (Elaboration.Shape.Scheme s)

variable {n : Nat} {a b : Ty n}

def arrow (x : TupleShape.Key a) (y : TupleShape.Key b) : TupleShape.Key (.arr a b) :=
  ⟨.arr x.val y.val, Bool.and_eq_true_iff.mpr ⟨x.property.1, y.property.1⟩,
    by simp only [TupleShape.lower, x.property.2, y.property.2]⟩

def pair (x : TupleShape.Key a) (y : TupleShape.Key b) : TupleShape.Key (.prod a b) :=
  ⟨.prod x.val y.val, Bool.and_eq_true_iff.mpr ⟨x.property.1, y.property.1⟩,
    by simp only [TupleShape.lower, x.property.2, y.property.2]⟩

def list (x : TupleShape.Key a) : TupleShape.Key (.list a) :=
  ⟨.list x.val, x.property.1, congrArg Ty.list x.property.2⟩

def boolean : TupleShape.Key (.bool : Ty n) := TupleShape.ofClear .bool rfl

/-- Flatten only the synthetic tail in the n-ary tuple rule. A
written pair in the final component keeps its own boundary. -/
def More (width : Nat) (x : TupleShape.Key a) (y : TupleShape.Key b)
    (z : TupleShape.Key (.prod a b)) : Prop :=
  ∃ rest, Elaboration.Shape.parts y.val = some rest ∧ rest.length = width ∧
    z.val = TupleShape.tuple (x.val :: rest)

/-- The same substitution is used at every occurrence of a parameter. -/
def Instance (keys : Schemes) (name : Elaboration.Key) (s : Core.Scheme)
    (args : Fin s.arity → Ty n) (x : TupleShape.Key (s.body.subst args)) : Prop :=
  ∃ f, keys name s = some f ∧ ∃ ks : ∀ i, TupleShape.Key (args i), x = f.subst ks

variable {ps : List String} {X Y : Forms ps}

/-- A fully written type determines the key. An instance of a
partial type is only admitted when the carrier has unique grouping. -/
abbrev Ascription (ns : Namespace) (ps : List String) (t : Surface.Ty) (x : Ty ps.length) : Prop :=
  TypeOf ns ps t.val x ∨ PartialDomain.FitsIn ns ps t (TupleShape.lower x)

/-- A whole wildcard is treated as omitted by `simple`. -/
def Binder (ns : Namespace) (ps : List String) (p : Surface.Pattern) (x : Ty ps.length) : Prop :=
  ∀ name t, simple p = some (name, some t) → Ascription ns ps t x

abbrev Keys (q : Site ps) := Locals q.ctx × TupleShape.Key q.type

/-- Local shape requirement of an extension. Each ordered child has
its own names, carriers and keys. -/
abbrev Rule (X : Forms ps) := ∀ {q n} {qs : Fin n → Site ps},
  X q qs → Keys q → (∀ i, Keys (qs i)) → Prop

def Rule.sum (l : Rule X) (r : Rule Y) : Rule (X.sum Y) :=
  fun op => match op with | .inl x => l x | .inr y => r y

def Rule.pull (f : X.Map Y) (r : Rule Y) : Rule X := fun x => r (f x)

def ordinary : Rule (Expression.ordinary ps) := fun op => nomatch op

variable {F : Fragment} {get : Lookup F} {ns : Namespace}

/-- One refinement of an intrinsic source tree. In particular a clear
result carrier does not waive any subexpression checks. -/
def Tracks (keys : Schemes) (R : Rule X)
    {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    Tree get ns ps X ls Γ e a → Locals Γ → TupleShape.Key a → Prop
  | .form op ts, δ, k => ∃ ks, R op (δ, k) ks ∧ ∀ i, Tracks keys R (ts i) (ks i).1 (ks i).2
  | .var (i := i) .., δ, k => δ.get i = some k
  | .global (k := name) r .., _, k => Instance keys name r.scheme r.args k
  | .bool, _, k => k = boolean
  | .paren u, δ, k | .block u, δ, k | .binop u, δ, k | .cons u, δ, k => Tracks keys R u δ k
  | .typed (t := t) _ u, δ, k => Ascription ns ps t k.val ∧ Tracks keys R u δ k
  | .app f x, δ, k => ∃ d, Tracks keys R f δ (arrow d k) ∧ Tracks keys R x δ d
  | .lam (p := p) _ _ u, δ, k => ∃ d r, k = arrow d r ∧ Binder ns ps p d.val ∧
      Tracks keys R u (δ.push _ (some d)) r
  | .letIn _ x u, δ, k => ∃ d, Tracks keys R x δ d ∧ Tracks keys R u (δ.push _ (some d)) k
  | .ite c t f, δ, k => Tracks keys R c δ boolean ∧ Tracks keys R t δ k ∧ Tracks keys R f δ k
  | .pair l r, δ, k => ∃ x y, k = pair x y ∧ Tracks keys R l δ x ∧ Tracks keys R r δ y
  | .tuple (xs := xs) l r, δ, k => ∃ x y, More (xs.length + 2) x y k ∧
      Tracks keys R l δ x ∧ Tracks keys R r δ y
  | .nil, _, k => ∃ x, k = list x
  | .list h t, δ, k => ∃ x, k = list x ∧ Tracks keys R h δ x ∧ Tracks keys R t δ k

end Silmaril.Logic.Lem.Reconstruction.Shape
