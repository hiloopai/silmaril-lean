module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Defs

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Proofs

open Core Library.Boolean

theorem realizes (w : Elaboration.World) (ok : w.rules.isSome) (r : Ref fragment 0) :
    letI := w.types
    Emitted.realizes (source w) w.runtime native model r := by
  let _ := w.types
  obtain ⟨_, ⟨o⟩, σ⟩ := r
  cases o with
  | neg =>
    change ((body .neg).map w.data).value w.runtime Fin.elim0 = _
    simp only [Term.value, Term.eval_map, w.dataLaw ok]
    funext x; cases x <;> rfl
  | bin b =>
    change ((body (.bin b)).map w.data).value w.runtime Fin.elim0 = _
    simp only [Term.value, Term.eval_map, w.dataLaw ok]
    funext x y; cases b <;> cases x <;> cases y <;> rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Proofs
