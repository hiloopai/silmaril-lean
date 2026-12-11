module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Determination
import Silmaril.Logic.Lem.Classes.Resolution.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Shape.Annotation

public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
open Core Elaboration Expression
open Elaboration.Shape (Locals)

variable {F : Fragment} {get : Lookup F} {ns : Namespace} {ps ls : List String}
    {X : Forms ps} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}
    {δ : Locals Γ} {k j : TupleShape.Key a} {keys : Schemes} {R : Rule X}

private theorem clear {n} {b : Ty n} (h : TupleShape.clear b) (x y : TupleShape.Key b) :
    x = y := (x.eq_of_clear h).trans (y.eq_of_clear h).symm

theorem ascription_unique {t} (h : Ascription ns ps t k.val) (g : Ascription ns ps t j.val) : k = j := by
  have layout : ∀ {x : Ty ps.length}, Ascription ns ps t x →
      ∃ leaf, Elaboration.Shape.TypeLayout ns ps leaf t.val x := by
    rintro _ (full | inst)
    · exact ⟨_, full⟩
    · exact ⟨_, inst.1⟩
  obtain ⟨_, left⟩ := layout h
  obtain ⟨_, right⟩ := layout g
  exact Subtype.ext (annotation_unique left right (k.property.2.trans j.property.2.symm))

private theorem byDomain (t : Tree get ns ps X ls Γ e a) (u : ByDomain t)
    (h : Tracks keys R t δ k) (g : Tracks keys R t δ j)
    {d x y : Ty ps.length} (hx : k.val = .arr d x) (hy : j.val = .arr d y) : x = y := by
  induction t with
  | paren _ ih | block _ ih => exact ih u h g hx hy
  | global r =>
    obtain ⟨cl, a, b, eq, covers⟩ := u
    obtain ⟨f, _, τ, rfl⟩ := h
    obtain ⟨f', _, μ, rfl⟩ := g
    rw [f.eq_of_clear cl] at hx
    rw [f'.eq_of_clear cl] at hy
    simp only [TupleShape.Key.subst, TupleShape.ofClear, eq, Ty.subst, Ty.arr.injEq] at hx hy
    have matchτ := (Classes.matchArgs_eq_some_iff (s := ⟨_, a⟩) covers _).mpr hx.1
    have matchμ := (Classes.matchArgs_eq_some_iff (s := ⟨_, a⟩) covers _).mpr hy.1
    rw [Option.some.inj (matchτ.symm.trans matchμ)] at hx
    exact hx.2.symm.trans hy.2
  | _ => exact u.elim

theorem rigid (t : Tree get ns ps X ls Γ e a) (u : Rigid t)
    (h : Tracks keys R t δ k) (g : Tracks keys R t δ j) : k = j := by
  induction t with
  | form | nil => exact clear u _ _
  | bool => exact h.trans g.symm
  | var => exact Option.some.inj (h.symm.trans g)
  | global =>
    obtain ⟨f, atF, x, rfl⟩ := h
    obtain ⟨f', atF', y, rfl⟩ := g
    cases Option.some.inj (atF.symm.trans atF')
    rw [show x = y from funext fun i => clear (u i) _ _]
  | typed => exact ascription_unique h.1 g.1
  | paren _ ih | block _ ih | binop _ ih | cons _ ih => exact ih u h g
  | app fn _ ih arg =>
    obtain ⟨x, f, hx⟩ := h
    obtain ⟨y, f', hy⟩ := g
    rcases u with rigid | ⟨cover, rigid⟩
    · exact Subtype.ext (Ty.arr.inj (congrArg Subtype.val (ih rigid f f'))).2
    · cases arg rigid hx hy
      exact Subtype.ext (byDomain fn cover f f' rfl rfl)
  | lam _ _ _ ih =>
    obtain ⟨d, r, rfl, bind, body⟩ := h
    obtain ⟨x, y, rfl, bind', body'⟩ := g
    have eq : d = x := by
      rcases u.1 with hd | ⟨name, t, ht⟩
      · exact clear hd d x
      · exact ascription_unique (bind name t ht) (bind' name t ht)
    subst x
    rw [ih u.2 body body']
  | letIn _ _ _ i l =>
    obtain ⟨x, val, body⟩ := h
    obtain ⟨y, val', body'⟩ := g
    cases i u.1 val val'
    exact l u.2 body body'
  | ite _ _ _ _ i l =>
    exact u.elim (fun a => i a h.2.1 g.2.1) (fun b => l b h.2.2 g.2.2)
  | pair _ _ i l =>
    obtain ⟨_, _, rfl, x, y⟩ := h
    obtain ⟨_, _, rfl, v, w⟩ := g
    rw [i u.1 x v, l u.2 y w]
  | tuple _ _ i l =>
    obtain ⟨_, _, ⟨_, p, _, s⟩, x, y⟩ := h
    obtain ⟨_, _, ⟨_, q, _, t⟩, v, w⟩ := g
    rw [l u.2 y w] at p
    rw [i u.1 x v, Option.some.inj (p.symm.trans q)] at s
    exact Subtype.ext (s.trans t.symm)
  | list _ _ i l =>
    obtain ⟨_, rfl, x, y⟩ := h
    obtain ⟨_, rfl, v, w⟩ := g
    exact u.elim (fun a => congrArg list (i a x v)) (fun b => l b y w)

theorem rigid_app_iff {f x : Surface.Expr} {b : Ty ps.length} {d : TupleShape.Key b}
    {fn : Tree get ns ps X ls Γ f.val (.arr b a)} (h : Tracks keys R fn δ (arrow d k))
    (fixed : Rigid fn) (arg : Tree get ns ps X ls Γ x.val b) :
    Tracks keys R (.app fn arg) δ j ↔ j = k ∧ Tracks keys R arg δ d := by
  constructor
  · rintro ⟨c, head, operand⟩
    have eq := Ty.arr.inj (congrArg Subtype.val (rigid fn fixed head h))
    exact ⟨Subtype.ext eq.2, (show c = d from Subtype.ext eq.1) ▸ operand⟩
  · rintro ⟨rfl, operand⟩
    exact ⟨d, h, operand⟩

theorem lambda_iff {p rest x rhs} {b : Ty ps.length} {d : TupleShape.Key b}
    (names : distinct (p :: rest)) (binder : DomainIn ns ps p x b)
    (body : Tree get ns ps X (x :: ls) (Γ.push b) (curry rest rhs).val a) :
    Tracks keys R (.lam names binder body) δ (arrow d k) ↔
      Binder ns ps p d.val ∧ Tracks keys R body (δ.push b (some d)) k := by
  constructor
  · rintro ⟨c, r, eq, valid, below⟩
    obtain ⟨hd, hr⟩ := Ty.arr.inj (congrArg Subtype.val eq)
    cases (show d = c from Subtype.ext hd)
    cases (show k = r from Subtype.ext hr)
    exact ⟨valid, below⟩
  · rintro ⟨valid, below⟩
    exact ⟨d, k, rfl, valid, below⟩

end Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
