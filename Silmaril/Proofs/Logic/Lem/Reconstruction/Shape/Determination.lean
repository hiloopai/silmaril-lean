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

private theorem annotation {t} (h : Elaboration.Shape.TypeOf ns ps t k.val)
    (g : Elaboration.Shape.TypeOf ns ps t j.val) : k = j :=
  Subtype.ext (annotation_unique h g (k.property.2.trans j.property.2.symm))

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
  | typed => exact annotation h.1 g.1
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
      · rcases bind name t ht with hb | hp
        · rcases bind' name t ht with hb' | hp
          · exact annotation hb hb'
          · exact clear (x.property.2 ▸ hp.1) _ _
        · exact clear (d.property.2 ▸ hp.1) _ _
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

end Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
