module

public import Silmaril.Logic.Lem.Shallow.Sized.History.Link
public import Silmaril.Logic.Lem.Shallow.Sized.Conditional.Thms

/-! # Lexical interpretations and final sentences of an interleaved claim -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Sized.History
open Elaboration Core
variable {t : Surface.Target} {ss : Sources} (b : Linked t ss)

/-- Recover the vector operations in the *preceding* world. Only the
policy and carrier table are shared with the final world. -/
def Linked.operations {w} (f : Extension w b.world) : Numeric.Adapter.Operations b.prepared.types w b.policy.rules :=
  Numeric.Adapter.operations b.policy.numeric (f.rules_eq.symm.trans b.files.extension.rules_eq)
    ((f.types_eq.symm.trans b.files.extension.types_eq).trans b.policy.aligned)

/-- Fixed jobs use the ordinary lexical obligation. Families use the
intrinsic reading of their original matrix at each admitted size. -/
def Goal.Holds : Goal b.world → Prop
  | .fixed q => originHolds q
  | .family q f => q.sourceAt (b.operations f).types
  | .conditional _ _ _ _ _ q f => q.Holds (b.operations f)

def Goal.curried : Goal b.world → Prop
  | .fixed q => curriedOrigin q
  | .family q f => q.curriedAt (b.operations f).types
  | .conditional _ _ _ _ _ q f => q.curried (b.operations f)

/-- All native sentences are on one final Core fragment. Map the
selected symbols, without resolving any spelling a second time. -/
def Goal.sentences : Goal b.world → Set (Sentence b.world.frag)
  | .fixed q => {q.sentence}
  | .family q f => Set.range fun ν => (q.groundAt (b.operations f) ν).map f.hom
  | .conditional _ _ _ _ _ q f => Set.range fun ν => (q.ground (b.operations f) ν).map f.hom

/-- With arbitrary final interpretations the old model is the reduct
along this site's suffix. No stability of later name resolution is needed. -/
theorem Goal.family_models_iff {w} (q : Sized.Claim w) (f : Extension w b.world)
    (M : Interpretation b.world.frag) :
    M ∈ (Core.plain.room b.world.frag).modelsOf ((Goal.family q f).sentences b) ↔
      ∀ ν, (q.groundAt (b.operations f) ν).holds (M.reduct f.hom) := by
  change (∀ s ∈ (Goal.family q f).sentences b, s.holds M) ↔ _
  simp only [Goal.sentences, Set.forall_mem_range, Sentence.holds_map]

/-- A successful constrained check always contributes at least one sentence. -/
theorem Goal.conditional_nonempty {w k ns kind h e} (q : Conditional.Body w ns e.val)
    (f : Extension w b.world) : ((Goal.conditional k ns kind h e q f).sentences b).Nonempty := by
  obtain ⟨ν, ok⟩ := q.inhabited
  exact ⟨_, ⟨⟨ν, ok⟩, rfl⟩⟩

theorem Goal.conditional_models_iff {w k ns kind h e} (q : Conditional.Body w ns e.val)
    (f : Extension w b.world) (M : Interpretation b.world.frag) :
    M ∈ (Core.plain.room b.world.frag).modelsOf ((Goal.conditional k ns kind h e q f).sentences b) ↔
      ∀ ν, (q.ground (b.operations f) ν).holds (M.reduct f.hom) := by
  change (∀ s ∈ (Goal.conditional k ns kind h e q f).sentences b, s.holds M) ↔ _
  simp only [Goal.sentences, Set.forall_mem_range, Sentence.holds_map]

def Goal.Targets (q : Goal b.world) : Prop :=
  ∀ s ∈ q.sentences b, Sized.Claim.targetTruth (Development.runtime b.world) s

def Linked.Targets : Prop := ∀ q ∈ b.files.goals, q.Targets b

end Silmaril.Logic.Lem.Shallow.Sized.History
