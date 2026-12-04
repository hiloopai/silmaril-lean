module

public import Silmaril.Machine.AArch64.Rel.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Proofs.Machine.AArch64.Rel.Exec

/-!
# AArch64 whole step, written as rules: proofs

Proofs about `Step` for `Silmaril.Machine.AArch64.Rel.Thms`.

**Agreement with the runner**, the two halves of `Step.iff_step`:

* `step_eq_of_step`: an outcome the rules allow is the outcome of `MState.step`. By cases
  on the rule. Each of the four cases is one of the four statements of
  `Silmaril.Machine.AArch64.Step.Thms` about how a step ends; the case `executes` then uses
  `exec_eq_of_execRel`.
* `step_step`: the outcome of `MState.step` is allowed by a rule. By cases on the fetch,
  then on whether the PC is `lastInstrAddress`, then on `decode`; the last case uses
  `execRel_exec`.

**The rules read backwards.** These five are proved by cases on the rule. They use no
statement about `MState.step` or `Instr.exec`, and neither agreement theorem.

* `eq_fetchFault_of_fetch_none`, `eq_unsupported_of_decode_none`,
  `eq_unsupported_of_last_address`, `execRel_of_fetch_decode`: under the premises of one
  rule, the outcome is the one of that rule.
* `execRel_of_step_retired`: a step that retires executed the instruction that the fetched
  word decodes to.

In a case whose rule does not fit the premises, two facts contradict each other: a fetch
that both fails and gives a word, a word that both decodes and does not, or a PC that both
is and is not `lastInstrAddress`. Where two rules fetched a word, the two words are equal
because `fetch` is a function.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Rel

open Silmaril.Machine.AArch64

/-! ## Agreement with the runner -/

/-- If the rules allow the outcome `o` for a step in `m`, then `MState.step` gives `o`. -/
theorem step_eq_of_step {m : MState} {o : Outcome} (h : Step m o) : m.step = o := by
  cases h with
  | fetchFails failed => exact MState.step_fetchFault failed
  | decodeRejects fetched rejected =>
    exact MState.step_unsupported_of_decode_none fetched rejected
  | lastAddress fetched last => exact MState.step_unsupported_of_last_address fetched last
  | executes fetched decoded notLast rule =>
    rw [MState.step_of_fetch_decode fetched decoded notLast]
    exact exec_eq_of_execRel rule

/-- The outcome of `MState.step` is allowed by a rule, for every state. -/
theorem step_step (m : MState) : Step m m.step := by
  cases fetched : fetch m.memory m.core.pc with
  | none =>
    rw [MState.step_fetchFault fetched]
    exact .fetchFails fetched
  | some word =>
    by_cases last : m.core.pc = lastInstrAddress
    · rw [MState.step_unsupported_of_last_address fetched last]
      exact .lastAddress fetched last
    · cases decoded : decode word with
      | none =>
        rw [MState.step_unsupported_of_decode_none fetched decoded]
        exact .decodeRejects fetched decoded
      | some instr =>
        rw [MState.step_of_fetch_decode fetched decoded last]
        exact .executes fetched decoded last (execRel_exec instr m)

/-! ## The rules read backwards -/

/-- If the fetch fails, the only outcome the rules allow is `fetchFault`. -/
theorem eq_fetchFault_of_fetch_none {m : MState} {o : Outcome}
    (failed : fetch m.memory m.core.pc = none) (h : Step m o) : o = .fetchFault := by
  cases h with
  | fetchFails => rfl
  | decodeRejects fetched => exact nomatch failed.symm.trans fetched
  | lastAddress fetched => exact nomatch failed.symm.trans fetched
  | executes fetched => exact nomatch failed.symm.trans fetched

/-- If a word is fetched that does not decode, the only outcome the rules allow is
`unsupported` with that word. -/
theorem eq_unsupported_of_decode_none {m : MState} {o : Outcome} {word : BitVec 32}
    (fetched : fetch m.memory m.core.pc = some word) (rejected : decode word = none)
    (h : Step m o) : o = .unsupported word := by
  cases h with
  | fetchFails failed => exact nomatch failed.symm.trans fetched
  | decodeRejects fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | lastAddress fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | executes fetched' decoded =>
    rw [Option.some.inj (fetched'.symm.trans fetched), rejected] at decoded
    exact nomatch decoded

/-- If a word is fetched at `lastInstrAddress`, the only outcome the rules allow is
`unsupported` with that word. -/
theorem eq_unsupported_of_last_address {m : MState} {o : Outcome} {word : BitVec 32}
    (fetched : fetch m.memory m.core.pc = some word) (last : m.core.pc = lastInstrAddress)
    (h : Step m o) : o = .unsupported word := by
  cases h with
  | fetchFails failed => exact nomatch failed.symm.trans fetched
  | decodeRejects fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | lastAddress fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | executes _ _ notLast => exact absurd last notLast

/-- If a word is fetched that decodes to `instr`, away from `lastInstrAddress`, then every
outcome the rules allow for the step is one that `ExecRel` allows for `instr`. -/
theorem execRel_of_fetch_decode {m : MState} {o : Outcome} {word : BitVec 32} {instr : Instr}
    (fetched : fetch m.memory m.core.pc = some word) (decoded : decode word = some instr)
    (notLast : m.core.pc ≠ lastInstrAddress) (h : Step m o) : ExecRel instr m o := by
  cases h with
  | fetchFails failed => exact nomatch failed.symm.trans fetched
  | decodeRejects fetched' rejected =>
    rw [Option.some.inj (fetched'.symm.trans fetched), decoded] at rejected
    exact nomatch rejected
  | lastAddress _ last => exact absurd last notLast
  | executes fetched' decoded' _ rule =>
    rw [Option.some.inj (fetched'.symm.trans fetched), decoded] at decoded'
    rw [Option.some.inj decoded']
    exact rule

/-- If a step retires and the fetched word decodes to `instr`, then `ExecRel` allows that
outcome for `instr`. The other three rules end in `fetchFault` or `unsupported`, so only
the rule `executes` can have given `retired`. That the PC is not `lastInstrAddress` is
therefore no premise. -/
theorem execRel_of_step_retired {m next : MState} {word : BitVec 32} {instr : Instr}
    (fetched : fetch m.memory m.core.pc = some word) (decoded : decode word = some instr)
    (h : Step m (.retired next)) : ExecRel instr m (.retired next) := by
  cases h with
  | executes fetched' decoded' _ rule =>
    rw [Option.some.inj (fetched'.symm.trans fetched), decoded] at decoded'
    rw [Option.some.inj decoded']
    exact rule

end Silmaril.Proofs.Machine.AArch64.Rel
