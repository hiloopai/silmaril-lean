module

public import Silmaril.Logic.Lem.Library.Lists.Fold.Literal.Defs
public import Silmaril.Logic.Lem.Library.Lists.Fold.Thms
import Silmaril.Proofs.Logic.Lem.Library.Lists.Fold.Literal

/-! # The parsed fold equations determine the designated functions -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Fold.Literal
open Core Recursion.Spine

/-- Existence for the specific source, including success of the ordinary
compiler. No hypothesis about lowering or shape is needed. -/
theorem certified (d : Fold) : ∃ q : Compiled (arms d), compile (arms d) = some q ∧ d.Matches q :=
  Proofs.certified d

theorem compiled_value (d : Fold) (q : Compiled (arms d)) (hq : compile (arms d) = some q)
    (δ : TyEnv 2) :
    @Term.value _ world.types _ _ world.runtime (q.body world.data world.lists) δ =
      @expected world.types _ (element d) (result d) δ d := by
  obtain ⟨v, hv, h⟩ := certified d
  cases Option.some.inj (hv.symm.trans hq)
  exact h.body _ _ _ (world.dataLaw rfl) (world.listsLaw rfl) δ

/-- The parsed printer is checked at the extension by the ordinary
definition. In particular the Isabelle right fold has order f, l, b. -/
theorem recorded (d : Fold) (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)
    (q : Compiled (arms d)) :
    ∃ decl, site d t = some decl ∧
      Records t (installed d q).frame ((scope d).bind (name d)) decl.val (publication (key d)) :=
  Proofs.recorded d t ht q

theorem after (d : Fold) (q : Compiled (arms d)) (hq : compile (arms d) = some q)
    {v : Elaboration.World} (f : Elaboration.Extension (installed d q) v) (δ : TyEnv 2) :
    v.lookup (key d) = some ⟨⟨2, schemeTy d⟩, f.hom _ (.inr .fresh)⟩ ∧
    v.runtimeAt f.types_eq _ (f.hom _ (.inr .fresh)) δ =
      @expected world.types _ (element d) (result d) δ d := by
  refine ⟨f.lookup (c := ⟨_, .inr .fresh⟩) (by simp [installed, Elaboration.World.extend]), ?_⟩
  exact (congrFun (congrFun (congrFun f.runtime_reduct _) (.inr .fresh)) δ).trans (compiled_value d q hq δ)

local instance : TypeModel := world.types

theorem targets_iff (d : Fold) (v : @Model world.types (decl (schemeTy d))) :
    (arms d).Targets world.lists (world.runtime.sum v) ↔ v = d.model (element d) (result d) := by
  obtain ⟨_, _, h⟩ := certified d
  exact h.targets_iff _ _ (world.listsLaw rfl) v

end Silmaril.Logic.Lem.Library.Lists.Fold.Literal
