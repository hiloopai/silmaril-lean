module

public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Thms

@[expose] public section

/-! # Basic valid sentences over the right signature

These sentences can be added to a refutation using
`unsat_of_query_with_builtin_theory_unsat`. Exact standard-model satisfiability uses
`IsStandard`.
-/

namespace Silmaril.Logic.Smt.NelsonOppen.UfliaBridge

open Silmaril.Logic.Institution.Examples

/-- Integer addition by zero on the right leaves its argument unchanged. -/
def addZeroSentence (U : Type) : FOL.Sentence (builtinLanguage U).toFOL :=
  let x : EQ.Term (builtinLanguage U).toFOL.toSignature (fun _ : Fin 1 => .int) .int := .var 0
  let zero : EQ.Term (builtinLanguage U).toFOL.toSignature (fun _ : Fin 1 => .int) .int :=
    .app (n := 0) (w := Fin.elim0) (.integer 0) (fun i => i.elim0)
  let sum : EQ.Term (builtinLanguage U).toFOL.toSignature (fun _ : Fin 1 => .int) .int :=
    .app (Uflia.Operation.add (A := emptySignature U)) (fun i => Fin.cases x (fun _ => zero) i)
  ⟨Fin.elim0, .all (funext fun i => i.elim0) (.eq sum x)⟩

/-- The Boolean literals denote distinct values. -/
def boolDistinctSentence (U : Type) : FOL.Sentence (builtinLanguage U).toFOL :=
  ⟨Fin.elim0, .not (.eq (.app (n := 0) (w := Fin.elim0) (.boolean false) (fun i => i.elim0))
    (.app (n := 0) (w := Fin.elim0) (.boolean true) (fun i => i.elim0)))⟩

theorem holds_addZeroSentence {U : Type} (C : Uflia.Carriers U) :
    (addZeroSentence U).Holds (builtinStructure C) := by
  intro ρ _
  exact Int.add_zero (ρ 0)

theorem holds_boolDistinctSentence {U : Type} (C : Uflia.Carriers U) :
    (boolDistinctSentence U).Holds (builtinStructure C) :=
  Bool.noConfusion

end Silmaril.Logic.Smt.NelsonOppen.UfliaBridge
