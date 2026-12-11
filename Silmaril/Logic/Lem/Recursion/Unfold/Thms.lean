module

public import Silmaril.Logic.Lem.Recursion.Unfold.Targets
import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Targets

/-! # Guarded lowering of the original Lem unfold and the unguarded obstruction -/

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold
open Core
variable (isa : Bool) (g : Family isa)

/-- Both induced families and every separated injective HOL4 link.
Agreement with every finite run is necessary and sufficient. -/
theorem targets_iff :
    letI := types isa
    ClosedTargets (sides isa) (onDomain isa g) ↔ ∀ δ f x ys, Trace (next isa δ f) x ys → g δ f x = ys :=
  Proofs.targets_iff isa g

/-- Construct a simultaneous interpretation with arbitrary results off the domain. -/
theorem realize (outside : Family isa) :
    letI := types isa
    ClosedTargets (sides isa) (onDomain isa (fun δ => solution isa δ (outside δ))) :=
  (targets_iff isa _).mpr fun δ f _ _ t => solution_eq isa δ _ f t

/-- Reusing an equation without its guard fails at every type assignment. -/
theorem unequal (δ : TyEnv 2) :
    letI := types isa
    (rawSides isa ()).1.value (model isa g) δ ≠ (rawSides isa ()).2.value (model isa g) δ :=
  Proofs.unequal isa g δ

theorem no_targets :
    letI := types isa
    ¬ ClosedTargets (rawSides isa) (model isa g) :=
  letI := types isa
  fun h => unequal isa g (fun _ => ⟨Bool, false⟩) ((closedTargets_iff ..).mp h () _)

theorem no_isabelle (u : Family true) :
    ¬ ToIsabelle.family.holds ⟨types true, model true u⟩
      (ToIsabelle.comparison (rawSides true ()).1 (rawSides true ()).2) :=
  letI := types true
  fun h => unequal true u (fun _ => ⟨Bool, false⟩) ((ToIsabelle.comparison_iff ..).mp h _ (emptyEnv _))

open HOL4.FromLem in
/-- Any single ground instance suffices to refute the proposed equation. -/
theorem no_hol4 (u : Family false) {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (expanded false) S) (N : HOL4.Model S)
    (std : @HOL4.FromLem.Standard _ (types false) B N.families)
    (agree : Agrees L (model false u) N) (σ : Fin 2 → HOL4.Ty O 0) :
    ¬ (HOL4.room S).Sat (.mk N)
      (.eq ((closed L (rawSides false ()).1).subst σ) ((closed L (rawSides false ()).2).subst σ)) := by
  intro h
  exact unequal false u _ (eq_of_heq ((closed_agrees std agree σ _).symm.trans
    ((heq_of_eq ((HOL4.Term.denote_eq_iff _ _ N _).mp h)).trans (closed_agrees std agree σ _))))

/-- The open body keeps its value after any extension of the two imports. -/
theorem after {v : Elaboration.World} (e : Elaboration.Extension (world isa) v)
    (δ : TyEnv 2) (u : Candidate isa δ) :
    letI := types isa
    let M := v.runtimeAt (e.types_eq.trans (imports isa).2.files.extension.types_eq)
    ((body isa).term.map e.hom).eval M δ ((emptyEnv δ).push u) = step isa δ u := by
  let _ := types isa
  intro M
  erw [Term.eval_map, show M.reduct e.hom = runtime isa from e.runtimeAt_reduct _]; rfl

end Silmaril.Logic.Lem.Recursion.Unfold
