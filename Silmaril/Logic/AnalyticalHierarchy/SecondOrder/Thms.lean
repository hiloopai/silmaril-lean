module

public import Silmaril.Logic.AnalyticalHierarchy.SecondOrder.Defs
import Silmaril.Proofs.Logic.AnalyticalHierarchy.SecondOrder.Semantics
import Silmaril.Proofs.Logic.AnalyticalHierarchy.SecondOrder.Scope

@[expose] public section

/-! Full-standard realization and scope preservation for the native compiler. -/

namespace Silmaril.Logic.AnalyticalHierarchy.SecondOrder

open Arithmetic.Hierarchy (Quantifier)
open SecondOrderArithmetic (fullStandard)

variable {n s level : ℕ} {q : Quantifier}

/-- Native evaluation of a compiled matrix realizes the original matrix at the
number and set assignments pulled back from the native environment. -/
theorem matrix_eval (p : Matrix n s) (ns : Names n) (ss : Names s) (ρ : fullStandard.Env ℕ) :
    (matrix ns ss p).henkinEval fullStandard ρ ↔ p.Realize (numbers ns ρ) (sets ss ρ) :=
  Proofs.Logic.AnalyticalHierarchy.SecondOrder.matrix_eval p ns ss ρ

/-- Native full-standard set binders realize the original blocks over every subset of ℕ. -/
theorem prenex_eval (p : Prenex q level n s) (ns : Names n) (ss : Names s)
    (ρ : fullStandard.Env ℕ) :
    (prenex ns ss p).henkinEval fullStandard ρ ↔ p.Realize (numbers ns ρ) (sets ss ρ) :=
  Proofs.Logic.AnalyticalHierarchy.SecondOrder.prenex_eval p ns ss ρ

theorem matrix_free (p : Matrix n s) (ns : Names n) (ss : Names s)
    {name : ℕ ⊕ ℕ} (h : name ∈ (matrix ns ss p).free) :
    IsParameter ns ss name :=
  Proofs.Logic.AnalyticalHierarchy.SecondOrder.matrix_free p ns ss h

theorem prenex_free (p : Prenex q level n s) (ns : Names n) (ss : Names s)
    {name : ℕ ⊕ ℕ} (h : name ∈ (prenex ns ss p).free) :
    IsParameter ns ss name :=
  Proofs.Logic.AnalyticalHierarchy.SecondOrder.prenex_free p ns ss h

theorem matrixClosed_closed (p : Matrix 0 0) : (matrixClosed p).Closed :=
  Proofs.Logic.AnalyticalHierarchy.SecondOrder.closed_of_parameters _
    (fun _ h => matrix_free p _ _ h)

theorem prenexClosed_closed (p : Prenex q level 0 0) : (prenexClosed p).Closed :=
  Proofs.Logic.AnalyticalHierarchy.SecondOrder.closed_of_parameters _
    (fun _ h => prenex_free p _ _ h)

private theorem no_slots {α : Type} (a : Fin 0 → α) : a = Fin.elim0 :=
  funext fun i => Fin.elim0 i

theorem matrixClosed_eval (p : Matrix 0 0) (ρ : fullStandard.Env ℕ) :
    (matrixClosed p).henkinEval fullStandard ρ ↔ p.Realize Fin.elim0 Fin.elim0 := by
  simpa only [matrixClosed, no_slots] using
    matrix_eval p (Names.ofSlots Fin.elim0) (Names.ofSlots Fin.elim0) ρ

theorem prenexClosed_eval (p : Prenex q level 0 0) (ρ : fullStandard.Env ℕ) :
    (prenexClosed p).henkinEval fullStandard ρ ↔ p.Realize Fin.elim0 Fin.elim0 := by
  simpa only [prenexClosed, no_slots] using
    prenex_eval p (Names.ofSlots Fin.elim0) (Names.ofSlots Fin.elim0) ρ

end Silmaril.Logic.AnalyticalHierarchy.SecondOrder
