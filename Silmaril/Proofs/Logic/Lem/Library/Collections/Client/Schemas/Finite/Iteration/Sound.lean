module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Defs

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Proofs
open Core Elaboration
open Recursion.Iteration (Kind Loop)
variable {w : World} {D : TypeModel} (h : Carriers w.types) (g : Carriers D)
  {s : Symbol w .subset} (i : Subset s) (u : Symbol w .union)
  {k : Kind} (z : Program k w) (δ : TyEnv 1) (d : Bool) (f : State w δ → State w δ) (x y : State w δ)

theorem subset (ok : Realized .subset g.subset w.frame) :
    w.runtime _ i.sym δ d x y = h.subset δ x y := by
  have hd : w.types = D := ok.choose
  subst D
  let _ := w.types
  erw [i.agrees]
  simp only [subsetBody, Term.value, Term.eval, inst]
  erw [eq_of_heq ((Ref.mk _ s.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ _), s.runtime_eq ok]
  rfl

theorem stop (ok : Realized .subset g.subset w.frame)
    (e : @Term.value _ w.types _ _ w.runtime (closes z.kernel.stop) =
      @Term.value _ w.types _ _ w.runtime (closes (kernel i u).stop)) :
    (loop z δ d f).stop x = h.subset δ (f x) x := by
  have eq := congrFun (congrFun (congrFun (congrFun e δ) d) f) x
  exact eq.trans (subset h g i δ d (f x) x ok)

theorem next (ok : Realized .union (Binary.union.value g) w.frame)
    (e : @Term.value _ w.types _ _ w.runtime (closes z.kernel.next) =
      @Term.value _ w.types _ _ w.runtime (closes (kernel i u).next)) :
    (loop z δ d f).next x = Binary.union.value h δ (f x) x := by
  have hd : w.types = D := ok.choose
  subst D
  have eq := congrFun (congrFun (congrFun (congrFun e δ) d) f) x
  apply eq.trans
  let _ := w.types
  simp only [closes, kernel, Term.value, Term.eval, inst]
  erw [eq_of_heq ((Ref.mk _ u.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ _), u.runtime_eq ok]
  rfl

open Sets.Iteration
variable (c : Checked k h)
theorem loop_bounded (n : Nat) :
    h.elts δ Var ((loop c.program δ d f).bounded n x) = bounded (decoded h δ f) n (h.elts δ Var x) := by
  let L := loop c.program δ d f
  have row := (bounded_iff h .hol δ f L.bounded).mp ⟨rfl, fun j => by
    funext a
    change (if (loop c.program δ d f).stop a then a else L.bounded j ((loop c.program δ d f).next a)) = _
    rw [c.stop, c.next]; rfl⟩
  have eq := congrFun (row n) (h.elts δ Var x)
  change h.elts δ Var (L.bounded n (h.encode δ Var (h.elts δ Var x))) = _ at eq
  erw [h.encode_elts] at eq
  exact eq

theorem trace :
    (loop c.program δ d f).Trace x y ↔ h.elts δ Var y ∈ unbounded (decoded h δ f) (h.elts δ Var x) := by
  erw [Loop.trace_iff, returns, exists_and_right, c.stop, h.subset_iff]
  have eq : decoded h δ f (h.elts δ Var y) = h.elts δ Var (f y) :=
    congrArg (fun x => h.elts δ Var (f x)) (h.encode_elts δ Var y)
  erw [eq]
  apply and_congr_left'
  apply exists_congr
  intro n
  erw [← loop_bounded h δ d f x c n]
  exact (carrier h δ).injective.eq_iff.symm

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Proofs
