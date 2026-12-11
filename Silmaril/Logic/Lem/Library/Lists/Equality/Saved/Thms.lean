module

public import Silmaril.Logic.Lem.Library.Lists.Equality.Saved.Defs
import Silmaril.Proofs.Logic.Lem.Library.Lists.Equality.Saved.Sound

/-! # Semantics of the retained list comparison -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Equality.Saved
open Core Elaboration

variable {w : World} (v : Checked w) (on : w.rules.isSome) (δ : TyEnv 1)

include on in
theorem Checked.equation : w.runtime _ v.sym δ = @Classes.Examples.listEqualBy (δ 0).carrier :=
  Proofs.equation v on δ

include on in
theorem Checked.structural {eq : (δ 0).carrier → (δ 0).carrier → Bool}
    (law : Structural eq) (xs ys : List (δ 0).carrier) :
    w.runtime _ v.sym δ eq xs ys = true ↔ xs = ys := by
  rw [v.equation on δ]
  exact listEqual law xs ys

end Silmaril.Logic.Lem.Library.Lists.Equality.Saved
