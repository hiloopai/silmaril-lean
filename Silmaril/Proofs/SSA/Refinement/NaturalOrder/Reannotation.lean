module

public import Silmaril.SSA.Refinement.NaturalOrder.Counter
public import Silmaril.SSA.Refinement.NaturalOrder.ReannotationDefs
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Necessary

/-! Independent proof for Neel Krishnaswami's *ssa-v2*, concurrent
invariant safety §2(f). Use half shares to realize the optimal fixed post. -/

public section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom Outbox.N5
variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}
  {Sp : Finset A → Set (Resources A)} {Q : Set (Val A × Resources A)}

theorem annotation_iff (hl : l ∈ D) :
    (∃ R F G, (Std.modelD16 A).Mt.SafeDRev Std.Fml.sem (fun _ => Q) Sp
      D (annotated l R F G) (part l (.num 0))) ↔ ∀ v, (v, part l v) ∈ Q := by
  constructor
  · rintro ⟨_, _, _, hs⟩ v
    exact ((annotated_necessary hs).2 v).choose_spec
  · intro all
    let R := occupied l
    let f := fun a => (half a R, half a R)
    have hR : Supports (↑D : Set A) R := fun _ h => congrArg occupied (h l hl)
    have hs := (safe_iff hl hR).mpr ⟨rfl, all⟩
    refine ⟨R, f, fun a _ => f a, ?_⟩
    exact hs.weaken (Finset.Subset.refl D) (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.empty_subset _)

end SSA.Refinement.NaturalOrder.N8.Proofs
