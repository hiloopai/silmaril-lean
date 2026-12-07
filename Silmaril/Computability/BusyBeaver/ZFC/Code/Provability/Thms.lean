module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Schema.Thms
public import Silmaril.Computability.BusyBeaver.Uniform.Thms
public import Silmaril.Logic.Halting.ZFC.Scoped.Thms
public import Silmaril.Logic.SetTheory.Thms

/-! # Halting and provability facts for the concrete refutation table

The first group consists of external facts about `refutationTable`, proved in Lean from the
existing consistency theorem for scoped ZFC in Lean's `ZFSet` model. The second group is
conditional. Its theorems take an `Arithmetization` of the scan together with a
`StandardInterpretation` (or the Löb rule) as hypotheses. No such arithmetization is
constructed here, so no closed native ZFC sentence is yet known to express the table's
executions.
-/

public section

namespace Silmaril.Computability.BusyBeaver.ZFC.SchemaCode

open Silmaril.Logic.Halting.ZFC
open Silmaril.Logic.Halting.ZFC.Certificates

/-! ## External facts -/

/-- The concrete table never halts on the blank tape, by the Lean consistency proof of scoped
ZFC in `ZFSet`. -/
theorem refutationTable_not_halts : ¬ refutationTable.Halts :=
  fun h => Silmaril.Logic.SetTheory.Theorems.zfc_consistent (refutationTable_halts.mp h)

/-- Every finite blank-start run prefix of the concrete table succeeds. -/
theorem refutationTable_runs (n : Nat) :
    (refutationTable.runFrom (TableCode.init 0 []) n).isSome := by
  cases h : refutationTable.runFrom (TableCode.init 0 []) n with
  | none => exact absurd ((TableCode.halts_iff_blocked _).mpr ⟨n, h⟩) refutationTable_not_halts
  | some _ => rfl

/-- The finite trace predicate of the concrete table is primitive recursive. -/
theorem refutationTable_trace_prim :
    Primrec fun n => (refutationTable.runFrom (TableCode.init 0 []) n).isSome :=
  Primrec.option_isSome.comp (TableCode.boundedRun_prim.comp (Primrec.const refutationTable)
    Primrec.id)

/-- The halting-room scan of the coding halts exactly when the concrete table halts. -/
theorem computation_halts_iff_table :
    (computation Godel.coding).Halts () ↔ refutationTable.Halts :=
  Godel.halts_iff_inconsistent.trans refutationTable_halts.symm

/-! ## Conditional facts through a hypothetical arithmetization -/

/-- Given an arithmetization `A` whose code formulas have the standard interpretation, the
truth of `A.haltingSentence` in `ZFSet` is equivalent to blank-start halting of the concrete
table. This is an abstract truth bridge, and `A` is a hypothesis. -/
theorem standard_haltingSentence_iff (A : Arithmetization)
    (standard : StandardInterpretation Godel.coding A) :
    A.haltingSentence.holds (M := ZFSet.{0}) ↔ refutationTable.Halts :=
  (standard_halting_iff Godel.coding A standard).trans computation_halts_iff_table

/-- Under the same hypothesis, scoped ZFC does not prove that the concrete table halts, as
expressed by `A`. -/
theorem not_provable_haltingSentence (A : Arithmetization)
    (standard : StandardInterpretation Godel.coding A) : ¬ Provable A.haltingSentence :=
  scoped_not_provable_halting Godel.coding A standard

/-- With the Löb rule for `A`'s proof predicate, scoped ZFC also does not prove that the
concrete table runs forever, as expressed by `A`. -/
theorem not_provable_nonhaltingSentence (A : Arithmetization) (loeb : A.Loeb) :
    ¬ Provable A.nonhaltingSentence :=
  scoped_not_provable_nonhalting A loeb

end Silmaril.Computability.BusyBeaver.ZFC.SchemaCode
