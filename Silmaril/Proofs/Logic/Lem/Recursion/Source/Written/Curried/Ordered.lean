module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Ordered

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Proofs
open Core Spine Spine.Ordered
open Elaboration (World Scope)
variable {w : World} {s : Scope} {b : Source.Binding} {ps : List String} {a u t : Ty ps.length}
  {I : TypeModel} {δ : TyEnv ps.length} {slot : Qualified.Slot w.frame s b ps u}
  (k : Template w.frame s b ps a t)

theorem ordered_premises : (ordered k).premises s = k.premises := by
  cases k with
  | whole | fallback | matrix | nested | boundary => rfl
  | guarded c => cases c; rfl
  | qualified c => cases c <;> rfl
  | pair p z e c h =>
    simp only [ordered, Template.premises]
    cases p.empty? <;> rfl

theorem functions {A B : Type} (f g : A → B) : f = g ↔ ∀ x, f x = g x :=
  ⟨congrFun, funext⟩

theorem diagonal {n} {a t : Ty n} {δ : TyEnv n} (p : Focus a t)
    (f : Val δ t) {g h : List (Val δ a) → Val δ t} (e : ∀ xs, g xs = h xs) :
    f = p.diagonal g ↔ ∀ xs, p.At xs f (h xs) := by rw [funext e]; exact diagonal_iff ..

variable (M : Model w.frag)

private theorem qualified_iff (cs : Qualified.Clauses slot a) (T : Model (Spine.decl slot.type)) :
    (qualified cs).Equations M T ↔ cs.Equations (M.sum T) := by
  refine forall_congr' fun δ => (functions _ _).trans (forall_congr' fun dm => ?_)
  cases cs with
  | whole p rhs shape z =>
    exact ⟨fun h xs => (congrArg (p.At xs (T _ .fresh δ dm)) h).mp (p.at_refl xs _), fun h => p.at_ext h⟩
  | list p => exact diagonal p _ (fun xs => by cases xs <;> rfl)
  | singleton p =>
    apply diagonal p
    intro xs
    cases xs with
    | nil => rfl
    | cons _ xs => cases xs <;> rfl
  | matrix l r =>
    apply diagonal l
    intro xs
    apply congrArg r.diagonal
    funext ys
    cases xs <;> cases ys <;> rfl

private theorem guarded_iff (cs : Guarded.Rows w.frame s b ps a t)
    (checked : ∀ c ∈ cs.premises, c.Lowered (w := w)) (T : Model (Spine.decl t)) :
    (guarded cs).Equations M T ↔ cs.Equations (M.sum T) := by
  cases cs with
  | mk c z e eq o p test yes =>
    have atRow (j : Fin 4) := checked _ (List.get_mem (Guarded.Rows.mk c z e eq o p test yes).premises j)
    let origin : Origin w s {b with body := e} := ⟨o, atRow 2, atRow 3⟩
    refine forall_congr' fun δ => diagonal o.pos _ fun xs => ?_
    rw [origin.arm_value (M.sum T) δ xs]
    let f := T _ .fresh δ
    let ρ := (emptyEnv δ).push f
    let sh := Directives.Inline.shift Fin.elim0 o.sig.result
    have value {a} (z : Term w.frag Fin.elim0 a) :
        (Indreln.Binders.rename sh z).eval M δ ρ = z.value M δ := by
      rw [Indreln.Binders.eval_rename]; rfl
    cases xs <;> exact congrArg₂ (fun x y => p.choose x y _) (value test) (value yes)

theorem ordered_iff (checked : ∀ c ∈ k.premises, c.Lowered (w := w)) (T : Model (Spine.decl t)) :
    (ordered k).Equations M T ↔ k.Equations (M.sum T) := by
  cases k with
  | whole => rfl
  | qualified cs => exact qualified_iff M cs T
  | guarded cs => exact guarded_iff M cs checked T
  | fallback p => exact forall_congr' fun δ => diagonal p _ (fun xs => by cases xs <;> rfl)
  | matrix l r =>
    refine forall_congr' fun δ => diagonal l _ fun xs => ?_
    apply congrArg r.diagonal
    funext ys
    cases xs <;> cases ys <;> rfl
  | boundary cs =>
    refine forall_congr' fun δ => diagonal cs.left _ fun xs => ?_
    apply congrArg cs.right.diagonal
    funext ys
    cases xs <;> cases ys <;> rfl
  | nested =>
    refine forall_congr' fun δ => (functions _ _).trans (forall_congr' fun xs => ?_)
    cases xs with
    | nil => rfl
    | cons _ xs => cases xs <;> rfl
  | pair p z e c h =>
    change (pair p z e c p.empty?).Equations M T ↔ _
    cases eq : p.empty? with
    | none =>
      cases h eq
      refine forall_congr' fun δ => (functions _ _).trans (forall_congr' fun xs =>
        (functions _ _).trans (forall_congr' fun ys => ?_))
      cases xs <;> cases ys <;> rfl
    | some rhs =>
      refine forall_congr' fun δ => (functions _ _).trans (forall_congr' fun xs =>
        (functions _ _).trans (forall_congr' fun ys => ?_))
      cases xs <;> cases ys <;> rfl

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Proofs
