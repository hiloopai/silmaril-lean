module

import Silmaril.Machine.SQLite.SelectDigit.Linked.Thms

/-! # Clients of the public prefix and linked-call contracts

The digit action uses Neel Krishnaswami's typed SSA via SimpleProfiles.
See NOTICES/KrishnaswamiSSA.
-/

namespace Silmaril.Machine.SQLite.SelectDigit.Examples

open Formats.Grammar.Prefix Logic.Hoare
open Formats.Tokenization (Bytes)

example : Bundle.Valid (Contract.entries (code digit) spec) := inferInstance
example : Bundle.Valid (Contract.specEntries spec grammar) := inferInstance
example : Bundle.Valid (Linked.goals Linked.linked digit) := inferInstance

example (input : Bytes) (obs : Observation Nat) :
    observe (statement digit) input = some obs ↔
      ∃ bs, statementGrammar obs.value bs ∧ input = bs ++ obs.rest ∧ obs.stop = bs.length :=
  Contract.observe_grammar (models .statement) input obs

example (input : Bytes) :
    statement digit input = none ↔ ∀ n rest, ¬ Spec.ofPrefix statementGrammar input n rest :=
  failure_iff (models .statement) input

-- Prefix and whole-input policies disagree on trailing bytes.
example : observe (statement digit) (lead ++ [57, 59, 0]) = some ⟨9, 9, [0]⟩ := by decide +kernel
example : Contract.whole (statement digit) (lead ++ [57, 59, 0]) = none := rfl
example : Contract.whole (statement digit) (lead ++ [48, 59]) = some 0 := rfl
example : statement digit (lead ++ [47, 59]) = none := rfl
example : statement digit (lead ++ [58, 59]) = none := rfl
example : statement digit (lead ++ [49, 50, 59]) = none := rfl
example : statement digit (lead ++ [49]) = none := rfl
example : statement digit [] = none := rfl

-- Distinguish failed lookup, an unresolved import and a rejecting return.
example : Linked.lookup Linked.linked digit ⟨0, 1⟩ = none := rfl
example : Linked.lookup Linked.unlinked digit (Linked.slot .statement) = none := rfl
example : (Linked.lookup Linked.linked digit (Linked.slot .statement)).map (· []) =
    some none := rfl

-- The symbol, ABI and binding are unchanged. Soundness alone permits
-- a provider which always rejects, but exact grammar agreement excludes it.
private def reject : Parser Nat := fun _ => none

example (input : Bytes) : Contract.sound digitSpec input (reject input) :=
  fun _ _ e => by cases e

example : ¬ Bundle.Valid (Linked.goals Linked.linked reject) := by
  intro h
  have hp := (Linked.linked_iff reject).mp h
  cases (hp [48] 0 []).mpr ((digit_models [48] 0 []).mp rfl)

end Silmaril.Machine.SQLite.SelectDigit.Examples
