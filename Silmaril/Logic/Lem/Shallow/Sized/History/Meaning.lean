module

public import Silmaril.Logic.Lem.Shallow.Sized.History.Link
public import Silmaril.Logic.Lem.Shallow.Sized.Thms

/-! # Lexical interpretations and final sentences of an interleaved claim -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Sized.History
open Elaboration Core
variable {t : Surface.Target} {ss : Sources} (b : Linked t ss)

/-- Recover the vector operations in the *preceding* world. Only the
policy and carrier table are shared with the final world. -/
def Linked.operations {w} (f : Extension w b.world) : Numeric.Adapter.Operations b.prepared.types w b.prepared.rules :=
  (Reconstruction.Expression.Read.Mixed.standardAt b.prepared
    ⟨w, f.rules_eq.symm.trans b.files.extension.rules_eq, f.types_eq.symm.trans b.files.extension.types_eq⟩).vectors

/-- Fixed jobs use the ordinary lexical obligation. Families use the
intrinsic reading of their original matrix at each size. -/
def Goal.Holds : Goal b.world → Prop
  | .fixed q => originHolds q
  | .family q f => q.sourceAt (b.operations f).types

def Goal.curried : Goal b.world → Prop
  | .fixed q => curriedOrigin q
  | .family q f => q.curriedAt (b.operations f).types

/-- All native sentences are on one final Core fragment. Map the
selected symbols, without resolving any spelling a second time. -/
def Goal.sentences : Goal b.world → Set (Sentence b.world.frag)
  | .fixed q => {q.sentence}
  | .family q f => Set.range fun ν => (q.groundAt (b.operations f) ν).map f.hom

/-- With arbitrary final interpretations the old model is the reduct
along this site's suffix. No stability of later name resolution is needed. -/
theorem Goal.family_models_iff {w} (q : Sized.Claim w) (f : Extension w b.world)
    (M : Interpretation b.world.frag) :
    M ∈ (Core.plain.room b.world.frag).modelsOf ((Goal.family q f).sentences b) ↔
      ∀ ν, (q.groundAt (b.operations f) ν).holds (M.reduct f.hom) := by
  change (∀ s ∈ (Goal.family q f).sentences b, s.holds M) ↔ _
  simp only [Goal.sentences, Set.forall_mem_range, Sentence.holds_map]

def Goal.Targets (q : Goal b.world) : Prop :=
  ∀ s ∈ q.sentences b, Sized.Claim.targetTruth (Development.runtime b.world) s

def Linked.Targets : Prop := ∀ q ∈ b.files.goals, q.Targets b

end Silmaril.Logic.Lem.Shallow.Sized.History
