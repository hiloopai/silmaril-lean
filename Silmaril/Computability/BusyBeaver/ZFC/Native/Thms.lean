module

public import Silmaril.Computability.BusyBeaver.ZFC.Native.Defs
public import Silmaril.Computability.BusyBeaver.ZFC.Code.Provability.Thms
import Silmaril.Proofs.Computability.BusyBeaver.ZFCNative

@[expose] public section

/-!
# The native halting sentence of a `TableCode`

For every table `p`, the closed membership sentence `haltingSentence p` is true in Lean's `ZFSet`
exactly when `p` halts from the blank tape. The proof goes through `stepFormula`, which relates
two encoded valid configurations exactly when `p.step` does, and an invariant (`Valid`) that
holds from the blank start configuration onwards. Scoped ZFC soundness then gives the
provability consequences, including the concrete refutation table. Nothing here evaluates or
enumerates that table.
-/

namespace Silmaril.Computability.BusyBeaver.ZFC.Native

open Silmaril.Logic.SetTheory.Inductive

universe u

/-- On a valid encoded configuration, the step formula relates it exactly to the encoding of
the next configuration. -/
theorem eval_stepFormula {n : Nat} (E : Fin n → ZFSet.{u}) (p : TableCode) (c d : Fin n)
    (cfg : TableCode.Cfg) (hc : E c = encCfg cfg) (hv : Valid p cfg) :
    (stepFormula p c d).eval E ↔ ∃ c', p.step cfg = some c' ∧ E d = encCfg c' :=
  Proofs.eval_stepFormula E p c d cfg hc hv.1 hv.2.1

/-- Every configuration reached from the blank start is valid. -/
theorem valid_runFrom {p : TableCode} {i : Nat} {c : TableCode.Cfg}
    (h : p.runFrom (TableCode.init 0 []) i = some c) : Valid p c :=
  Proofs.valid_runFrom h

/-- Exact `ZFSet` semantics: the native sentence holds iff `p` halts from the blank tape. -/
theorem holds_haltingSentence (p : TableCode) :
    Formula.holds (M := ZFSet.{u}) (haltingSentence p) ↔ p.Halts :=
  (Proofs.holds_haltingSentence p).trans (TableCode.halts_iff_blocked p).symm

/-- Scoped ZFC soundness: a native proof of halting implies actual halting. -/
theorem halts_of_provable {p : TableCode}
    (h : Silmaril.Logic.Halting.ZFC.Provable (haltingSentence p)) : p.Halts :=
  let ⟨d⟩ := h
  (holds_haltingSentence.{0} p).1
    (Silmaril.Logic.SetTheory.Theorems.zfc_zfset_sound d Fin.elim0 (by simp))

/-- The native halting sentence of the concrete refutation table is false in `ZFSet`. -/
theorem not_holds_haltingSentence_refutationTable :
    ¬ Formula.holds (M := ZFSet.{u}) (haltingSentence SchemaCode.refutationTable) :=
  fun h => SchemaCode.refutationTable_not_halts ((holds_haltingSentence _).1 h)

/-- Scoped ZFC does not prove the native halting sentence of the concrete refutation table. -/
theorem not_provable_haltingSentence_refutationTable :
    ¬ Silmaril.Logic.Halting.ZFC.Provable (haltingSentence SchemaCode.refutationTable) :=
  fun h => SchemaCode.refutationTable_not_halts (halts_of_provable h)

/-- A scoped ZFC proof of the refutation table's native halting sentence yields a scoped ZFC
refutation. The two steps are soundness of the native sentence (`halts_of_provable`) and the
exact refutation-search theorem `refutationTable_halts`. This does not use ex falso from the
consistency proof. -/
theorem provable_bot_of_provable_haltingSentence_refutationTable
    (h : Silmaril.Logic.Halting.ZFC.Provable (haltingSentence SchemaCode.refutationTable)) :
    Silmaril.Logic.Halting.ZFC.Provable .bot :=
  SchemaCode.refutationTable_halts.mp (halts_of_provable h)

end Silmaril.Computability.BusyBeaver.ZFC.Native
