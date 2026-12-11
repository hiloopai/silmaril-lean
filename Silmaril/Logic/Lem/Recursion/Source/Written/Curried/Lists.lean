module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.RowThms

/-! # Selection on one list, including shadowing of the matched parameter -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Core Spine
open Elaboration (World Scope Premise)
variable {w : World} {s : Scope} {b : Source.Binding} {ps : List String} {a t : Ty ps.length}
  {I : TypeModel} {δ : TyEnv ps.length}

def row {ls : List String} {Γ : Ctx ps.length ls.length} {u : Ty ps.length} (e : Surface.Expr)
    (x : Term w.frag Γ u) : Premise w.frag ps := ⟨ls, Γ, e.val, u, x⟩

def single (b : Source.Binding) (e : Surface.Expr) (z : Term w.frag (one t) t) : Dispatch w ps t :=
  ⟨[row (ls := [Source.name b]) e z], fun δ v f => v (0 : Fin 1) ((emptyEnv δ).push f)⟩

def list (o : Spine.Plan w.frame s b) : Dispatch w o.sig.params o.sig.result :=
  ⟨[o.nil.child, o.cons.child], fun δ v f => o.pos.diagonal fun xs =>
    match xs with
    | [] => v (0 : Fin 2) ((emptyEnv δ).push f)
    | x :: xt => o.pos.restoreValue o.split.reuses (v (1 : Fin 2) (((emptyEnv δ).push (a := .list o.elt) xt).push f) x)⟩

theorem diagonal_iff {n} {a t : Ty n} {δ : TyEnv n} (p : Focus a t)
    (f : Val δ t) (g : List (Val δ a) → Val δ t) :
    f = p.diagonal g ↔ ∀ xs, p.At xs f (g xs) := by
  induction p with
  | here => exact ⟨fun h xs => congrFun h xs, fun h => funext h⟩
  | next a p ih => exact ⟨fun h xs x => (ih _ _).mp (congrFun h x) xs, fun h => funext fun x => (ih _ _).mpr (fun xs => h xs x)⟩

theorem list_iff (o : Spine.Origin w s b) (M : Model w.frag) (T : Model (Spine.decl o.sig.result)) :
    (list o.toPlan).Equations M T ↔ o.Equations (M.sum T) :=
  forall_congr' fun δ => (diagonal_iff o.pos (T _ .fresh δ) _).trans
    (forall_congr' fun xs => by cases xs <;> rfl)

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
