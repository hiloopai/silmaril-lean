module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Goals
public import Silmaril.Logic.Lem.Reconstruction.Standard
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Goals

/-! # Truth of the actual linked obligations in terms of the chosen source trees -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Core Elaboration
variable {P : Profile} {A : Alignment P} {v : World}

theorem goals_eq {t reg w fs} (b : Build t reg w fs)
    (x : BatchTree P t fs (eraseBuild b)) (h : x.Matches A) :
    (goals b x h).map GoalTree.claim = b.obligations :=
  Proofs.file_goals b.files x.files h

theorem GoalTree.Realized.toLocal {x : GoalTree A v} {N : Interpretation x.claim.origin.frag}
    {μ : x.Meaning N.types} (law : x.Realized N μ) : x.LocallyRealized N μ :=
  ⟨law.1, law.2.1, fun δ => ⟨_, x.agrees.2, law.2.2 δ⟩⟩

theorem GoalTree.origin_iff (x : GoalTree A v) (N : Interpretation x.claim.origin.frag)
    (μ : x.Meaning N.types) (law : x.Realized N μ) :
    x.claim.body.sentence.holds N ↔ x.Holds N μ :=
  Proofs.origin x N μ law.toLocal

/-- No pinned-runtime or model-admission premise. The primitive and
form laws must hold in the reduct along the actual obligation map. -/
theorem GoalTree.holds_iff_of_local (x : GoalTree A v) (M : Interpretation v.frag)
    (μ : x.Meaning M.types) (law : x.LocallyRealized (M.reduct x.claim.extension.hom) μ) :
    x.claim.sentence.holds M ↔ x.Holds (M.reduct x.claim.extension.hom) μ :=
  (Sentence.holds_map _ M _).trans (Proofs.origin x (M.reduct x.claim.extension.hom) μ law)

theorem GoalTree.holds_iff (x : GoalTree A v) (M : Interpretation v.frag)
    (μ : x.Meaning M.types) (law : x.Realized (M.reduct x.claim.extension.hom) μ) :
    x.claim.sentence.holds M ↔ x.Holds (M.reduct x.claim.extension.hom) μ :=
  x.holds_iff_of_local M μ law.toLocal

/-- The adapted institution pins the imports and primitive batches.
Entailment here concerns the two induced target rooms. -/
theorem GoalTree.targets {r D fs} (b : DevelopmentWith r D fs) (x : GoalTree A b.world)
    (μ : x.Meaning x.claim.origin.types) (law : x.Realized (Development.runtime x.claim.origin) μ) :
    let S := Development.adapted b
    let truth := x.Holds (Development.runtime x.claim.origin) μ
    (∀ V, ((Development.hol4 V).I.obj S).Entails ∅ (HOL4.FromLem.Family.sentence V x.claim.sentence) ↔ truth) ∧
      ((Development.isabelle.I.obj S).Entails ∅ (ToIsabelle.translate x.claim.sentence) ↔ truth) := by
  obtain ⟨hol, isa⟩ := obligation_targets b x.claim
  have source := x.origin_iff (Development.runtime x.claim.origin) μ law
  exact ⟨fun V => (hol V).trans source, isa.trans source⟩

end Silmaril.Logic.Lem.Reconstruction.Whole
