module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Typed
import Silmaril.Logic.Lem.Elaboration.Shape.Thms

public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
open Core Elaboration
open Expression (Forms Lookup Tree registered)
open Elaboration.Shape (Locals)

variable {F : Fragment} {get : Lookup F} {ns : Namespace} {ps ls : List String}
    {X Y : Forms ps} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}
    {δ : Locals Γ} {k : TupleShape.Key a} {known : Key → Core.Scheme → Prop}
    {keys : Schemes} {R : Rule X}

theorem fits {t} (h : Ascription ns ps t k.val) : Annotation.Fits ns ps t a :=
  h.elim (fun ht => .inl (k.property.2 ▸ ht.lowers)) (fun inst => .inr ⟨k, inst⟩)

theorem erase (h : Typed known keys ns ps R ls Γ δ e k) :
    Expression.Typed known ns ps X ls Γ e a := by
  induction h with
  | global args free res found _ => exact .global args free res found
  | form op _ _ _ ih => exact .form op ih
  | var h i _ => exact .var h i
  | bool => exact .bool
  | paren _ ih => exact .paren ih
  | block _ ih => exact .block ih
  | @typed _ _ _ _ _ _ key h _ ih => exact .typed (fits (k := key) h) ih
  | binop _ ih => exact .binop ih
  | cons _ ih => exact .cons ih
  | app _ _ i j => exact .app i j
  | lam d h _ _ ih => exact .lam d h ih
  | letIn h _ _ i j => exact .letIn h i j
  | ite _ _ _ i j l => exact .ite i j l
  | pair _ _ i j => exact .pair i j
  | tuple _ _ _ i j => exact .tuple i j
  | nil => exact .nil
  | list _ _ i j => exact .list i j

theorem typed (t : Tree get ns ps X ls Γ e a) (h : Tracks keys R t δ k) :
    Typed (registered get) keys ns ps R ls Γ δ e k := by
  induction t with
  | global r free res found => exact .global r.args free res (by simp [registered, found]) h
  | form op _ ih =>
    obtain ⟨ks, ho, hs⟩ := h
    exact .form op ks ho fun i => ih i (hs i)
  | var p i => exact .var p i h
  | bool => exact h.symm ▸ .bool
  | paren _ ih => exact .paren (ih h)
  | block _ ih => exact .block (ih h)
  | typed _ _ ih => exact .typed h.1 (ih h.2)
  | binop _ ih => exact .binop (ih h)
  | cons _ ih => exact .cons (ih h)
  | app _ _ i j => obtain ⟨_, f, x⟩ := h; exact .app (i f) (j x)
  | lam d a _ ih =>
    obtain ⟨_, _, rfl, p, body⟩ := h
    exact .lam d a p (ih body)
  | letIn b _ _ i j => obtain ⟨_, x, u⟩ := h; exact .letIn b (i x) (j u)
  | ite _ _ _ i j l => exact .ite (i h.1) (j h.2.1) (l h.2.2)
  | pair _ _ i j => obtain ⟨_, _, rfl, x, y⟩ := h; exact .pair (i x) (j y)
  | tuple _ _ i j => obtain ⟨_, _, p, x, y⟩ := h; exact .tuple p (i x) (j y)
  | nil => obtain ⟨_, rfl⟩ := h; exact .nil
  | list _ _ i j => obtain ⟨_, rfl, x, y⟩ := h; exact .list (i x) (j y)

theorem intrinsic (symbols : ∀ k s, known k s → registered get k s)
    (h : Typed known keys ns ps R ls Γ δ e k) :
    ∃ t : Tree get ns ps X ls Γ e a, Tracks keys R t δ k := by
  induction h with
  | global args free res found ok =>
    obtain ⟨⟨s, c⟩, eq, rfl⟩ := Option.map_eq_some_iff.mp (symbols _ _ found)
    exact ⟨.global ⟨s, c, args⟩ free res eq, ok⟩
  | form op ks ok _ ih =>
    exact ⟨.form op (fun i => (ih i).choose), ks, ok, fun i => (ih i).choose_spec⟩
  | var p i ok => exact ⟨.var p i, ok⟩
  | bool => exact ⟨.bool, rfl⟩
  | paren _ ih => exact ⟨.paren ih.choose, ih.choose_spec⟩
  | block _ ih => exact ⟨.block ih.choose, ih.choose_spec⟩
  | @typed _ _ _ _ _ _ key h _ ih =>
    exact ⟨.typed (fits (k := key) h) ih.choose, h, ih.choose_spec⟩
  | binop _ ih => exact ⟨.binop ih.choose, ih.choose_spec⟩
  | cons _ ih => exact ⟨.cons ih.choose, ih.choose_spec⟩
  | app _ _ i j => exact ⟨.app i.choose j.choose, _, i.choose_spec, j.choose_spec⟩
  | lam d a p _ i => exact ⟨.lam d a i.choose, _, _, rfl, p, i.choose_spec⟩
  | letIn h _ _ i j => exact ⟨.letIn h i.choose j.choose, _, i.choose_spec, j.choose_spec⟩
  | ite _ _ _ i j l =>
    exact ⟨.ite i.choose j.choose l.choose, i.choose_spec, j.choose_spec, l.choose_spec⟩
  | pair _ _ i j => exact ⟨.pair i.choose j.choose, _, _, rfl, i.choose_spec, j.choose_spec⟩
  | tuple ok _ _ i j => exact ⟨.tuple i.choose j.choose, _, _, ok, i.choose_spec, j.choose_spec⟩
  | nil => exact ⟨.nil, _, rfl⟩
  | list _ _ i j => exact ⟨.list i.choose j.choose, _, rfl, i.choose_spec, j.choose_spec⟩

theorem mapForms (t : Tree get ns ps X ls Γ e a) (f : X.Map Y) (r : Rule Y) :
    Tracks keys r (t.mapForms f) δ k ↔ Tracks keys (r.pull f) t δ k := by
  induction t <;> simp only [Tree.mapForms, Tracks, *, Rule.pull]

end Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
