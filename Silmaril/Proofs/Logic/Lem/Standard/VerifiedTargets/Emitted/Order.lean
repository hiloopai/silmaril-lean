module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Defs

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Proofs

open Core ToIsabelle.Basic.Order
variable {w : Elaboration.World} (L : Inputs w) (ok : w.rules.isSome)
  {d} {Γ : Ctx 0 d} (ρ : @Env _ _ w.types Fin.elim0 Γ)

private theorem tag_eq (o : Ordering) :
    letI := w.types
    (tag L o).eval w.runtime Fin.elim0 ρ = L.view.symm (.up o) := by
  have h := L.exported.atSymbol (i := (0 : Fin 1)) (c := tags.symm o) rfl (by cases o <;> rfl) (L.ctor o).property
    (fun _ => ⟨Bool, false⟩) (fun i : Fin 0 => i.elim0)
  apply L.view.eq_symm_apply.mpr
  exact (congrArg L.view h).trans ((make ..).trans (congrArg ULift.up (tags.apply_symm_apply o)))

private theorem test_eq (o : Ordering) (x : @Val _ w.types Fin.elim0 ord) :
    letI := w.types
    (hit L o).eval w.runtime Fin.elim0 ρ x = true ↔ L.view x = .up o := by
  let _ := w.types
  unfold hit Datatype.Group.useOp; erw [Term.eval_map, L.ops.agrees]
  exact (test L.exported.layout Datatype.Adapter.anchor (fun _ => ⟨Bool, false⟩) (tags.symm o) x).trans
    (iff_of_eq (congrArg (L.view x = ULift.up ·) (tags.apply_symm_apply o)))

include ok in
private theorem cond_eq (x y n : Term w.frag Γ .bool) :
    letI := w.types
    (cond x y n).eval w.runtime Fin.elim0 ρ =
      if (show Bool from x.eval w.runtime Fin.elim0 ρ) then y.eval w.runtime Fin.elim0 ρ else n.eval w.runtime Fin.elim0 ρ := by
  simp only [cond, Term.eval, Term.eval_map, w.dataLaw ok]; rfl

include ok in
private theorem branch_eq (o : Ordering) (x : Term w.frag Γ ord) (y n : Term w.frag Γ .bool) :
    letI := w.types
    (branch L o x y n).eval w.runtime Fin.elim0 ρ =
      if (L.view (x.eval w.runtime Fin.elim0 ρ)).down = o then y.eval w.runtime Fin.elim0 ρ else n.eval w.runtime Fin.elim0 ρ := by
  let _ := w.types
  simp only [branch, cond_eq ok, Term.eval]
  erw [cond_eq ok]; simp only [Term.eval]
  have h := test_eq L ρ o (x.eval w.runtime Fin.elim0 ρ)
  by_cases eq : (L.view (x.eval w.runtime Fin.elim0 ρ)).down = o
  · erw [ite_eq_left (h.mpr (congrArg ULift.up eq)), ite_eq_left eq]; rfl
  · erw [ite_eq_right (fun e => eq (congrArg ULift.down (h.mp e))), ite_eq_right eq]; rfl

include ok in
private theorem three_eq (x : Term w.frag Γ ord) (l m g : Term w.frag Γ .bool) :
    letI := w.types
    (three L x l m g).eval w.runtime Fin.elim0 ρ =
      caseOrdering (l.eval w.runtime Fin.elim0 ρ) (m.eval w.runtime Fin.elim0 ρ)
        (g.eval w.runtime Fin.elim0 ρ) (L.view (x.eval w.runtime Fin.elim0 ρ)) := by
  let _ := w.types
  simp only [three, cond_eq ok]
  erw [branch_eq L ok, branch_eq L ok]
  rcases L.view (x.eval w.runtime Fin.elim0 ρ) with ⟨_ | _ | _⟩ <;> rfl

include ok in
theorem realizes (isa : Bool) (x : Ref fragment 0) :
    Emitted.realizes (source L) w.runtime (native isa) (model L.view) x := by
  let _ := w.types
  obtain ⟨_, ⟨o⟩, σ⟩ := x
  cases o with
  | tag o => exact tag_eq L _ o
  | both => exact Boolean.realizes w ok (Boolean.ref (.bin .conj))
  | cases | first | last =>
    funext a b c d
    simp only [source, Term.value, Term.eval]; erw [three_eq L ok]; rfl
  | greater wrap =>
    funext x l g
    cases wrap <;> simp only [source, Bool.false_eq_true, ↓reduceIte, Term.value, Term.eval]
    all_goals try erw [cond_eq ok _ (.bool true)]
    all_goals erw [branch_eq L ok]
    all_goals cases isa <;>
      change (if (L.view x).down = .gt then g else l) = caseOrdering l l g (L.view x) <;>
      rcases L.view x with ⟨_ | _ | _⟩ <;> rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Proofs
