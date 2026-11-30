module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Defs
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Adapter.Encoding
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Adapter.Oracle

/-! # Run checked ground DPLL(T) on the frontend clauses -/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Adapter

open Calculus

variable {U : Type} {A : Uflia.Signature U} {s : Skeleton A}
variable {Γ : Uflia.Problem A} {test : Option (AtomTest A)}

/-- Ask the caller for evidence about the projected trail. A SAT answer supplies the
original interpretation, while the Boolean trail supplies the gates. Search trails assign
each index at most once. The wrapper declines repeated-index inputs. -/
def liftOracle (s : Skeleton A) (oracle : TheoryOracle s.atoms) : TheoryOracle (atoms s) :=
  fun σ =>
    if distinct : (σ.map (·.atom)).Nodup then
      match oracle (projectQuery s σ) with
      | none => none
      | some (.sat M holds) => some (.sat (expand M (gateValues s σ)) (by
          exact holds_trailTheory.mpr (Proofs.expand_holds distinct M (holds_trailTheory.mp holds))))
      | some (.unsat refutes) => some (.unsat (by
          rintro ⟨M, holds⟩
          exact refutes ⟨M.reduct (inclusion A),
            holds_trailTheory.mpr (Proofs.query_holds M (holds_trailTheory.mp holds))⟩))
    else none

/-- Invoke the existing search on the clausifier output and retain its derivation. -/
def run (s : Skeleton A) (oracle : TheoryOracle s.atoms) :
    Option (CheckedResult (liftOracle s oracle) (problem s) []) :=
  Search.solve (liftOracle s oracle) (problem s)

/-- Return evidence in the original room for the original assertions. -/
def toSourceCertificate
    {oracle : Oracle Γ test}
    (answer : CheckedResult (liftOracle (skeleton Γ test) oracle) (problem (skeleton Γ test)) []) :
    SourceCertificate Γ :=
  match answer with
  | ⟨.sat M, derivation⟩ =>
    .sat (M.reduct (inclusion A)) (by exact Proofs.source_of_model (test := test) M derivation.sat_model)
  | ⟨.unsat, derivation⟩ =>
    .unsat (by
      rintro ⟨M, holds⟩
      exact derivation.unsat ⟨_, Proofs.model_of_source (test := test) M holds⟩)

/-- Clausify, search, and return a certificate for the source problem. The none case is unknown. -/
def solve (Γ : Uflia.Problem A) (test : Option (AtomTest A)) (oracle : Oracle Γ test) :
    Option (SourceCertificate Γ) :=
  (run (skeleton Γ test) oracle).map toSourceCertificate

/-- Read the verdict while retaining the unknown case. -/
def verdict (answer : Option (SourceCertificate Γ)) : Option Bool :=
  answer.map fun
    | .sat .. => true
    | .unsat .. => false

/-- A refutation yields an entailment proof in the original room.
A model of the negated goal or an unknown search result yields no proof. -/
def proveEntailment (Γ : Uflia.Problem A) (goal : Uflia.Formula A) (test : Option (AtomTest A))
    (oracle : Oracle (negatedGoal Γ goal) test) :
    Option (PLift ((Uflia.room A).Entails (sourceTheory Γ) goal)) :=
  match solve (negatedGoal Γ goal) test oracle with
  | some (.unsat refutes) => some ⟨by exact Proofs.entails_of_refutation refutes⟩
  | _ => none

end Silmaril.Logic.Smt.DPLLT.Clausification.Adapter
