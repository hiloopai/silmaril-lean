module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Judgements.Thms
public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Institution.Thms
public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Partial.Thms

/-! Pair-lawful interpretations over Option and Part. A zero test branches left;
the primitive increments a word. Malformed destructors fail. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence.Examples

inductive Value
  | word (n : ℕ)
  | pair (a b : Value)
  deriving DecidableEq

def model {M : Type → Type} [Monad M] (fail : {A : Type} → M A) : Model Unit M Value where
  unit := .word 0
  pair := .pair
  inl := id
  inr := id
  unpair
    | .pair a b => pure (a, b)
    | _ => fail
  split
    | .word 0 => pure (.inl (.word 0))
    | .word (n + 1) => pure (.inr (.word (n + 1)))
    | _ => fail
  app _ a := match a with
    | .word n => pure (.word (n + 1))
    | _ => fail
  abort _ := fail

def opt := model (M := Option) none
def part := model (M := Part) Part.none

theorem opt_pairs : opt.PairLawful := ⟨fun _ _ => rfl⟩
theorem part_pairs : part.PairLawful := ⟨fun _ _ => rfl⟩

def input (_ : ℕ) : Value := .word 0
def expanded (p : ℕ × ℕ) : Value := .word p.2

/-- The handler reads register zero after a jump-site overwrite. -/
def overwrite : Region ℕ ℕ Unit :=
  .join (.let1 0 (.app () (.var 0)) (.br 4 .unit)) 4 1 (.br 5 (.var 0))

/-- The same overwrite on a back edge. The second invocation must see the new value. -/
def incrementLoop : Loop.Region ℕ ℕ Unit :=
  .loop (.br 4 .unit) 4 1
    (.case (.val (.var 0)) 2 (.let1 0 (.app () (.var 2)) (.br 4 (.var 1)))
      2 (.br 5 (.var 0)))

def forever : Loop.Region ℕ ℕ Unit := .loop (.br 4 .unit) 4 1 (.br 4 (.var 1))

def invalid : Region ℕ ℕ Unit := .let2 0 1 (.val .unit) (.br 5 (.var 0))

/-- A free input beyond version zero, admissible in the raw institution. -/
def openInput : Institution.SSAJudgement (ℕ × ℕ) ℕ Unit :=
  ⟨⟨{(0, 0), (0, 1)}, .br 5 (.var (0, 0)), .br 5 (.var (0, 1))⟩,
    by simp [Region.IsSSA, Val.fv], by simp [Region.IsSSA, Val.fv]⟩

end Silmaril.SSA.LambdaRTL.Version.Equivalence.Examples
