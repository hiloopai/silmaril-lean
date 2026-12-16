module

public import Silmaril.Logic.Hoare.Typed.Pointwise.Thms
public import Silmaril.Semantics.Operational.Maximal.Thms

/-! # Demonic Hoare logic for maximal executions -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Typed.Runs

open Silmaril.Semantics.Operational

variable {Prog A S E X : Type*} (M : HasRuns (Prog × A) S E X)

/-- Only a maximal return satisfying the postcondition counts as success. -/
def returns (q : Set X) : RunObservation E X → Prop
  | .finite _ (.terminal (.returned x)) => x ∈ q
  | _ => False

/-- Missing entry, reachable UB and terminal traps fail partial correctness.
Every maximal return must satisfy the postcondition. -/
def liberal (c : Prog) (q : Set X) (a : A) : Prop :=
  (∃ s, M.initial (c, a) s) ∧ ¬ M.toHasOpSem.UBReachable (c, a) ∧
    ∀ trace out, M.Observes (c, a) (.finite trace (.terminal out)) →
      returns q (.finite trace (.terminal out))

/-- Finiteness alone permits blocked or stuck executions. -/
def progress (c : Prog) (a : A) : Prop :=
  M.Terminates (c, a) ∧ ∀ trace,
    ¬ M.Observes (c, a) (.finite trace .blocked) ∧ ¬ M.Observes (c, a) (.finite trace .stuck)

/-- Existential success ignores other runs and reachable UB. -/
def May (c : Prog) (q : Set X) (a : A) : Prop :=
  ∃ obs, M.Observes (c, a) obs ∧ returns q obs

abbrev model : Pointwise (Program.plain Prog) where
  State _ := A
  Post _ _ := Set X
  valid := liberal M
  ends := progress M

abbrev logic := (model M).logic

@[reducible] instance : HasHoareLogic (Program.plain Prog) M := ⟨logic M⟩

/-- One entry. From true, either return via false or take a silent
self-loop. The next decision can again choose the self-loop. -/
def choice : HasRuns (Unit × Unit) Bool Unit Unit where
  initial _ s := s = true
  semantics.step s l _ := s = true ∧ l = none
  semantics.observe s out := s = false ∧ out = .returned ()
  semantics.blocked _ := False
  semantics.ub _ := False

end Silmaril.Logic.Hoare.Typed.Runs
