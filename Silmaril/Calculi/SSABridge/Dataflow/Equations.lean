module

public import Silmaril.Calculi.SSABridge.Dataflow.Programs
public import Silmaril.Calculi.SSABridge.Dataflow.Model
import Silmaril.Proofs.Calculi.SSABridge.Dataflow.Programs
import Silmaril.Proofs.Calculi.SSABridge.Dataflow.Control

/-!
# Decision criteria for Neel Krishnaswami's equations and three native Let theories

Equality of sequential normal forms characterizes the **full** named
relations restricted at their endpoints. Only the direction introducing
parallel pairs needs the admission test.
-/

public section

namespace Silmaril.Calculi.SSABridge.Dataflow

open Isotope
open scoped Elgot.Nondet

variable {P E : Type} {Δ : SSA.Ctx (sig P E)}

namespace Plan

theorem reduced_normal (a : Plan P E) : a.normal.Reduced := Proofs.Dataflow.reduced_normal a

@[simp] theorem normal_normal (a : Plan P E) : a.normal.normal = a.normal :=
  a.reduced_normal.normal_eq

@[simp] theorem admitted_normal (a : Plan P E) : a.normal.admitted := a.reduced_normal.admitted

theorem sample_mem (a : Plan P E) (i : Bool) : a.sample i ∈ₘ a.outcomes :=
  Proofs.Dataflow.sample_mem a i

theorem sample_eq_iff (a : Plan P E) : a.sample false = a.sample true ↔ a.pure :=
  Proofs.Dataflow.sample_eq_iff a

theorem iterRun_eq (right : Bool) (a : Plan P E) : Model.iterRun right a = a.outcomes :=
  Proofs.Dataflow.iterRun_eq right a

theorem parRun_eq (right : Bool) (a : Plan P E) : Model.parRun right a = a.outcomes :=
  Proofs.Dataflow.parRun_eq right a

theorem outcomes_normal (a : Plan P E) : a.outcomes = a.normal.outcomes :=
  Proofs.Dataflow.outcomes_normal a

/-- Tagged outcomes detect dependence, including a repeated effectful result. -/
theorem outcomes_iff (a b : Plan P E) : a.outcomes = b.outcomes ↔ a.normal = b.normal :=
  ⟨Proofs.Dataflow.normal_of_outcomes, fun h =>
    a.outcomes_normal.trans ((congrArg outcomes h).trans b.outcomes_normal.symm)⟩

end Plan

namespace Program

variable (x y : Program P E Δ)

@[simp] theorem normal_normal : x.normal.normal = x.normal := by
  cases x <;> simp [normal]

@[simp] theorem admitted_normal : x.normal.admitted := by
  cases x <;> simp [normal, admitted]

theorem source_normal : SSA.Eqv x.source x.normal.source := Proofs.Dataflow.program_source_normal x

theorem iter_normal :
    LetIter.LocallyNameless.Equiv false .nil (context Δ) (toIter x.source) (toIter x.normal.source) B :=
  Proofs.Dataflow.program_iter_normal x

theorem par_normal (hx : x.admitted) : LetParIter.Equiv false .nil x.typing x.normal.typing :=
  Proofs.Dataflow.program_par_normal x hx

/-- Connect the native code containing actual parallel pairs to the library's
sequential translation, at the specified typing witnesses. -/
theorem par_serial (hx : x.admitted) : LetParIter.Equiv false .nil x.typing (parDerivation x.source) :=
  Proofs.Dataflow.program_par_serial x hx

theorem iter_iff :
    LetIter.LocallyNameless.Equiv false .nil (context Δ) (toIter x.source) (toIter y.source) B ↔
      x.normal = y.normal :=
  ⟨fun h => Proofs.Dataflow.normal_of_iter (.equiv h),
    fun h => x.iter_normal.trans (h.symm ▸ y.iter_normal.symm)⟩

theorem iterAbort_iff :
    LetIter.LocallyNameless.AbortEquiv false .nil (context Δ) (toIter x.source) (toIter y.source) B ↔
      x.normal = y.normal :=
  ⟨Proofs.Dataflow.normal_of_iter, fun h => .equiv ((x.iter_iff y).mpr h)⟩

theorem source_iff : SSA.Eqv x.source y.source ↔ x.normal = y.normal :=
  ⟨fun h => (x.iterAbort_iff y).mp (toIter_eqv h),
    fun h => x.source_normal.trans (h.symm ▸ y.source_normal.symm)⟩

/-- This direction permits arbitrary parallel operands. -/
theorem normal_of_par (h : LetParIter.Equiv false .nil x.typing y.typing) : x.normal = y.normal :=
  Proofs.Dataflow.normal_of_par h

theorem par_iff (hx : x.admitted) (hy : y.admitted) :
    LetParIter.Equiv false .nil x.typing y.typing ↔ x.normal = y.normal :=
  ⟨x.normal_of_par y, fun h => (x.par_normal hx).trans (h.symm ▸ (y.par_normal hy).symm)⟩

@[simp] theorem admitted_serial : x.serial.admitted := by
  cases x <;> simp [serial, admitted]

@[simp] theorem source_serial : x.serial.source = x.source := by
  cases x <;> simp [serial, source, dispatch]

private theorem serial_admitted_iff (hx : x.admitted) (hy : y.admitted) :
    LetParIter.Equiv false .nil (parDerivation x.source) (parDerivation y.source) ↔
      SSA.Eqv x.source y.source := by
  rw [source_iff, ← x.par_iff y hx hy]
  exact ⟨fun h => (x.par_serial hx).trans (h.trans (y.par_serial hy).symm),
    fun h => (x.par_serial hx).symm.trans (h.trans (y.par_serial hy))⟩

/-- The standard inclusion uses sequential pairs, so it needs no fork guard. -/
theorem serial_iff :
    LetParIter.Equiv false .nil (parDerivation x.source) (parDerivation y.source) ↔
      SSA.Eqv x.source y.source := by
  have e := serial_admitted_iff x.serial y.serial x.admitted_serial y.admitted_serial
  rwa [source_serial, source_serial] at e

variable (a b : Program P E (A :: Δ))

theorem embed_case : Morphism.CaseIter.embed a.caseCode = toIter a.source :=
  Proofs.Dataflow.program_embed_case a

theorem case_normal :
    LetCase.LocallyNameless.Equiv false .nil (context (A :: Δ)) a.caseCode a.normal.caseCode B :=
  Proofs.Dataflow.program_case_normal a

theorem case_iff :
    LetCase.LocallyNameless.Equiv false .nil (context (A :: Δ)) a.caseCode b.caseCode B ↔
      a.normal = b.normal :=
  ⟨fun h => (a.iter_iff b).mp (a.embed_case ▸ b.embed_case ▸ Morphism.CaseIter.embed_equiv h),
    fun h => a.case_normal.trans (h.symm ▸ b.case_normal.symm)⟩

theorem caseAbort_iff :
    LetCase.LocallyNameless.AbortEquiv false .nil (context (A :: Δ)) a.caseCode b.caseCode B ↔
      a.normal = b.normal :=
  ⟨fun h => (a.iterAbort_iff b).mp (a.embed_case ▸ b.embed_case ▸ h.toLetIter),
    fun h => .equiv ((a.case_iff b).mpr h)⟩

end Program
end Silmaril.Calculi.SSABridge.Dataflow
