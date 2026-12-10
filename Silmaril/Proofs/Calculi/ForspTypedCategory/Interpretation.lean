module

public import Silmaril.Calculi.ForspTypedCategory.Effects.Defs

/-! # Folding erased trees and their deterministic reference paths -/

public section
namespace Silmaril.Calculi.ForspTypedCategory.Proofs

open CategoryTheory ForspTyped Forsp.Reference Elgot
open ITree.Interpret (fold fold_vis fold_ret)

universe u
variable {m : Type → Type u} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

private theorem fold_path {X : Type} {t v : Requests X}
    (ht : ForspITree.Reaches (Forsp.graph handler) t v) :
    fold (E := Event) (ForspElgot.eventHandler (referenceHandler m)) t =
      fold (E := Event) (ForspElgot.eventHandler (referenceHandler m)) v := by
  induction ht with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨p, st, k, _, rfl, rfl, rfl⟩ := step
    rw [ih, fold_vis]
    exact pure_bind (handler p st) _

theorem interpret_reference {A B : Interface} (f : A ⟶ B) {body : Value}
    (hb : Relabel f.erase body) (z : Realization A) :
    ForspElgot.code rules (referenceHandler m) body z.store =
      pure (.ok (transport f hb z).store) := by
  have hr := (tree_returns_iff f hb z _).mpr rfl
  have eq := fold_path (m := m) hr
  rw [fold_ret] at eq
  exact (ForspElgot.fold_denote rules (referenceHandler m) _).symm.trans eq

end Silmaril.Calculi.ForspTypedCategory.Proofs
