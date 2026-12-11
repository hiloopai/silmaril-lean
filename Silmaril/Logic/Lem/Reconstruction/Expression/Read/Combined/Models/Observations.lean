module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded

/-! # Source operations that need not occur in a compiled selector -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models
open Core Pattern
variable {D : TypeModel} {O : @Observations D} {F : Fragment} {R : Model F}
    {ps : List String} {n : Nat} {q : Site ps} {qs : Fin n → Site ps}

/-- A view observes the image of a constructor, a field, a literal or
a built-in relation. Its test and selector are separate operations. -/
def views (M : Model F) {k} : {a : Ty k} → Pat R a → Prop
  | _, .wild | _, .bind _ => True
  | _, .via v p => (∀ δ, v.shape.rel M δ = v.shape.rel R δ) ∧ views M p
  | _, .both p q => views M p ∧ views M q

def arms {r : Resolver R ps.length} (M : Model F) : Pattern.Source.Form r q qs → Prop
  | .input _ _ a => ∀ i, views M (a.pat i)
  | .function _ _ _ a => ∀ i, views M (a.pat i)

/-- The selector can erase the public constructor. Require a justified
lexical spelling implementing the injection in both models. -/
def unary {w : Elaboration.World} {obs : @Observations w.types}
    {r : @Resolver w.types obs _ w.runtime ps.length} (ns : Elaboration.Namespace) (M : @Model w.types w.frag) :
    Pattern.Source.Guard.Unary.Form r q qs → Prop
  | .localLet (l := l) (a := a) (b := b) _ u =>
    letI := w.types
    letI := obs
    views M u.pat ∧ u.make.value M = u.make.value w.runtime ∧
      ∃ fn : Term w.frag l.ctx (.arr b a),
        Pattern.Linker.Justified w ns (Linker.child (ps := ps) l ⟨u.loc, .ident u.path⟩ fn) ∧
        (∀ δ ρ, fn.eval w.runtime δ ρ = u.make.value w.runtime δ) ∧
        ∀ δ ρ, fn.eval M δ ρ = u.make.value M δ

open Sugar Sugar.Source Sugar.Source.Meaning
variable {cfg : Config R ps.length}

def binders (M : Model F) : {l : Locals ps.length} → {seen : List String} → {bs : List Binder} →
    {a : Ty ps.length} → {x : Query a} → Binders qs cfg l seen bs x → Prop
  | _, _, _, _, _, .test .. | _, _, _, _, _, .list .. | _, _, _, _, _, .set .. => True
  | _, _, _, _, _, .quant (p := p) _ _ xs => views M p ∧ binders M xs
  | _, _, _, _, _, .collect (p := p) _ _ _ xs => views M p ∧ binders M xs
  | _, _, _, _, _, .image (p := p) _ _ xs => views M p ∧ binders M xs

/-- Observe the actual monad specialization and any explicit miss.
This imposes no monad laws and makes no implicit choice. -/
def actions {m : MonadInfo F} {b : Ty ps.length} {e : Surface.Expr} (M : Model F) :
    {l : Locals ps.length} → {bs : List (Surface.Pattern × Surface.Expr)} → Actions qs cfg m b e l bs → Prop
  | _, _, .done .. => True
  | _, _, .bind (a := a) (p := p) _ _ _ xs =>
    (∀ δ, bindValue δ M m a b = bindValue δ R m a b) ∧ views M p ∧ actions M xs
  | _, _, .bindCase (a := a) (p := p) miss _ _ _ xs =>
    (∀ δ, bindValue δ M m a b = bindValue δ R m a b) ∧
    (∀ δ, M _ miss (fun _ => (applyT m.t b).denote δ) = R _ miss (fun _ => (applyT m.t b).denote δ)) ∧
    views M p ∧ actions M xs

def sugar (M : Model F) {l : Locals ps.length} :
    {e : Surface.ExprNode} → {a : Ty ps.length} → Sugar.Source.Meaning.Form qs cfg l e a → Prop
  | _, _, .list .. | _, _, .empty .. | _, _, .set .. => True
  | _, _, .quant _ xs => binders M xs
  | _, _, .collect _ xs => binders M xs
  | _, _, .image xs => binders M xs
  | _, _, .action _ xs => actions M xs

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models
