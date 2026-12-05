module

public import Silmaril.Computability.Pds.Raw.Defs
public import Silmaril.Computability.Pds.Grammar.Thms

/-!
# The raw parser successor

`rawProgram` is the grammar parser with a raw-input continuation at `done`. It performs the
same field parser and echo operations as the existing query reader, then halts at the continuation
boundary. The parsed bits are on the echo stack in reverse order, and an unconsumed suffix stays
on the input stack. This is the finite-stack handoff used by the next record-writing tranche.

The continuation deliberately does not run `Checker.valid`. Parsing and semantic validation stay
separate until a later machine stage supplies the validity checks.

The parser's `QLbl.lst ListSite.letters LPos.l1` exit is the first record boundary. The proof
module exposes that run as `rawStates_run`, with the declared-state field reversed on `out` and
the letters, rules, edges, finals, root and stack still on `inp`.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Raw

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Grammar
open Turing

/-- The raw parser's continuation. It stops after the seven encoded fields have been read,
without applying the complete-input verdict. -/
def rawProgram : QLbl → TM2.Stmt alph QLbl St
  | .done => TM2.Stmt.halt
  | l => queryProgram l

/-- Bool-input finite-stack parser for a raw encoded query. -/
def rawReader : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := alph
  Λ := QLbl
  main := .lst ListSite.states LPos.l1
  σ := St
  initialState := .start
  m := rawProgram

/-- The parser agrees with the grammar at every field label. -/
theorem rawReadsQuery : ReadsQuery rawProgram := by
  intro l hl
  cases l <;> simp_all [rawProgram, ctrlLbl, queryProgram]

end Silmaril.Computability.Pds.Raw

end
