module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Unicode.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

inductive SimpleCaseMapping where
  | lower | upper | title

structure SimpleCaseDeltas where
  lower : Int
  upper : Int
  title : Int

def SimpleCaseDeltas.forMapping (mapping : SimpleCaseMapping) (deltas : SimpleCaseDeltas) : Int :=
  match mapping with
  | .lower => deltas.lower
  | .upper => deltas.upper
  | .title => deltas.title

/-- Applying a delta to this inclusive interval stays in one scalar range. -/
def ValidCaseShift (first last : Nat) (delta : Int) : Prop :=
  (0 ≤ (first : Int) + delta ∧ (last : Int) + delta < 0xd800) ∨
    (0xe000 ≤ (first : Int) + delta ∧ (last : Int) + delta < 0x110000)

instance (first last : Nat) (delta : Int) : Decidable (ValidCaseShift first last delta) := by
  unfold ValidCaseShift
  infer_instance

def ValidCaseTargets : ScalarIntervalTree SimpleCaseDeltas → Prop
  | .empty => True
  | .interval first last deltas left right =>
    ValidCaseShift first last deltas.lower ∧ ValidCaseShift first last deltas.upper ∧
      ValidCaseShift first last deltas.title ∧ ValidCaseTargets left ∧ ValidCaseTargets right

instance instDecidableValidCaseTargets (ranges : ScalarIntervalTree SimpleCaseDeltas) :
    Decidable (ValidCaseTargets ranges) :=
  match ranges with
  | .empty => isTrue True.intro
  | .interval first last deltas left right =>
    haveI := instDecidableValidCaseTargets left
    haveI := instDecidableValidCaseTargets right
    inferInstanceAs (Decidable (ValidCaseShift first last deltas.lower ∧
      ValidCaseShift first last deltas.upper ∧ ValidCaseShift first last deltas.title ∧
      ValidCaseTargets left ∧ ValidCaseTargets right))

end Silmaril.Languages.Starlark.Functions.Builtins
