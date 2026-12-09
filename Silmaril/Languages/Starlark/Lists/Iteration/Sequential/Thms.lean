module

public import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Steps.Thms
import Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Sequential

public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

theorem sequentialExhausted_iff (cursor : SequentialCursor) :
    cursor.exhausted = true ↔ SequentialSteps cursor none :=
  Proofs.Languages.Starlark.Lists.Iteration.sequentialExhausted_iff cursor

theorem sequential_collect_end {cursor : SequentialCursor} (step : SequentialSteps cursor none) : cursor.collect = [] :=
  Proofs.Languages.Starlark.Lists.Iteration.sequential_collect_end step

theorem sequential_collect_next {cursor rest : SequentialCursor} {item : Value}
    (step : SequentialSteps cursor (some (item, rest))) : cursor.collect = item :: rest.collect :=
  Proofs.Languages.Starlark.Lists.Iteration.sequential_collect_next step

/-- Each rune visit advances one to four bytes within the same input. This
byte bound is independent of any consumer's visit budget. -/
theorem sequential_rune_width {ordinal : Bool} {cursor : RuneCursor} {result : Value} {rest : SequentialCursor}
    (step : SequentialSteps (.runes ordinal cursor) (some (result, rest))) :
    ∃ offset, cursor.offset < offset ∧ offset ≤ cursor.offset + 4 ∧ offset ≤ cursor.source.size ∧
      rest = .runes ordinal ⟨cursor.source, offset⟩ :=
  Proofs.Languages.Starlark.Lists.Iteration.sequential_rune_width step

end Silmaril.Languages.Starlark.Lists.Iteration
