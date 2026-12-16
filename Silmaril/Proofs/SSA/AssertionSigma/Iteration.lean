module

public import Silmaril.SSA.AssertionSigma.Iteration.Defs

/-! Continuity of substitution and evaluation in the answer monad. -/

public section

namespace Silmaril.SSA.AssertionSigma.Proofs

open OmegaCompletePartialOrder

universe u

variable {R X Y A : Type u} [OmegaCompletePartialOrder R] [OmegaCompletePartialOrder A]

private theorem continuous_of_eval {f : A → Transformer R X}
    (h : ∀ k, ωScottContinuous (fun a => f a k)) : ωScottContinuous f :=
  ωScottContinuous.of_monotone_map_ωSup
    ⟨fun _ _ e k => (h k).monotone e, fun c => ContinuousHom.ext _ _ fun k => (h k).map_ωSup c⟩

theorem bind_left (s : X → Transformer R Y) : ωScottContinuous (fun t => bind t s) := by
  apply continuous_of_eval
  intro k
  change ωScottContinuous (fun t : Transformer R X => t (fun x => s x k))
  fun_prop

theorem bind_right (t : Transformer R X) : ωScottContinuous (bind (Y := Y) t) := by
  apply continuous_of_eval
  intro k
  change ωScottContinuous (fun s : X → Transformer R Y => t (fun x => s x k))
  apply t.ωScottContinuous.comp
  fun_prop

theorem unfold_cont (b : X → Transformer R (Y ⊕ X)) (k : Y → R) :
    ωScottContinuous (unfold b k) := by
  apply ωScottContinuous.of_apply₂
  intro x
  apply (b x).ωScottContinuous.comp
  apply ωScottContinuous.of_apply₂
  intro z
  cases z with
  | inl y => exact ωScottContinuous.const
  | inr x => exact ωScottContinuous.apply x

theorem eval_cont {D : Type u} (d : D) (k : Y → R) :
    ωScottContinuous (fun t : D × X → Transformer R Y => fun x => t (d, x) k) := by
  fun_prop

theorem unfold_eval {D : Type u} (b : D × X → Transformer R (Y ⊕ X)) (d : D)
    (k : Y → R) (u : D × X → Transformer R Y) :
    (fun x => bind (b (d, x)) (Sum.elim ret fun z => u (d, z)) k) =
      unfold (fun x => b (d, x)) k (fun x => u (d, x) k) := by
  funext x
  apply congrArg (b (d, x))
  funext z
  cases z <;> rfl

end Silmaril.SSA.AssertionSigma.Proofs
