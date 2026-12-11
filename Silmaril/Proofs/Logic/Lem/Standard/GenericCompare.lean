module

public import Silmaril.Logic.Lem.Standard.GenericCompare.Defs

/-! # Decoding the original comparator with the installed datatype -/

public section
namespace Silmaril.Logic.Lem.Standard.GenericCompare.Proofs

open Core Elaboration
open VerifiedTargets.Emitted.Order (Inputs)
open ToIsabelle.Basic.Order (installed)

variable {w : World} (L : Inputs w)

private theorem disjoint : Function.Injective (returned L rfl) := by
  have read (o) : L.view (returned L rfl o) = .up o :=
    installed.{0} (fun _ => ⟨Bool, false⟩) L.exported o (L.ctor o).property
  exact fun _ _ h => ULift.up_injective ((read _).symm.trans ((congrArg L.view h).trans (read _)))

variable (lib : @Sugar.Library w.types _ w.runtime)

theorem eval (δ : TyEnv 1) (less equal : (δ 0).carrier → (δ 0).carrier → Bool) (x y : (δ 0).carrier) (o : Ordering) :
    letI := w.types
    (body lib L).value w.runtime δ less equal x y = returned L rfl o ↔
      choose (less x y) (equal x y) = o := by
  let _ := w.types
  have chosen : (body lib L).value w.runtime δ less equal x y =
      returned L rfl (choose (less x y) (equal x y)) := by
    simp only [body, Term.value, Term.eval]
    erw [Sugar.eval_branch, Sugar.eval_branch]
    change (if less x y then _ else if equal x y then _ else _) = _
    unfold choose
    split
    · rfl
    · split <;> rfl
  exact chosen ▸ (disjoint L).eq_iff

theorem checked {c : w.frag.Const scheme} {D : TypeModel} (same : w.types = D)
    (saved : @Term.value _ w.types _ _ w.runtime (body lib L) = w.runtime scheme c) :
    ∀ δ less equal x y o, w.runtimeAt same scheme c δ less equal x y = returned L same o ↔
      choose (less x y) (equal x y) = o := by
  cases same
  intro δ less equal x y o
  change w.runtime scheme c δ less equal x y = _ ↔ _
  rw [← saved]
  exact eval L lib δ less equal x y o

end Silmaril.Logic.Lem.Standard.GenericCompare.Proofs
