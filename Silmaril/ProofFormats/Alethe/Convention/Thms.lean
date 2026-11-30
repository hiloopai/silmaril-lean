module

public import Silmaril.ProofFormats.Alethe.Convention.Defs
public import Silmaril.ProofFormats.Alethe.Thms
public import Silmaril.Logic.Smt.Convention.Thms

@[expose] public section

namespace Silmaril.ProofFormats.Alethe.Convention

open Silmaril.Logic Silmaril.Logic.Smt.Uflia
open Silmaril.Logic.Smt (SE)
open Silmaril.Consequence
open Silmaril.Consequence.Resolution (Holds)

universe i

variable {U : Type} {A : Signature U} {background : Set (Formula A)} {Input : Type i}

/-- Replay the Alethe proof against the supplied assertions. -/
def assertionsChecker : SoundChecker (Refutation.Unsat Holds) (fun _ => List UInt8) where
  check assertions proof := (checkAssertions assertions proof).toOption.isSome
  sound {p e} h v hv := by
    cases he : checkAssertions p e with
    | error => simp [he, Except.toOption] at h
    | ok a => cases a; exact checkAssertions_sound he ⟨v, hv⟩

/-- A sound reduction to the assertions whose Alethe proof will be checked. -/
def reduction (source : Input → Smt.Uflia.Convention.Problem A background)
    (emit : Input → List SE) (preserves : ∀ i, PreservesModels (source i) (emit i)) :
    SoundReduction (fun i => (room A).Unsatisfiable ((source i).refutation Smt.Uflia.Convention.neg))
      (Refutation.Unsat Holds) :=
  SoundReduction.ofFunction emit fun i h ⟨M, hM⟩ =>
    (preserves i M hM).elim h

/-- Check proof bytes against the assertions emitted for this SMT refutation. -/
def checker (source : Input → Smt.Uflia.Convention.Problem A background)
    (emit : Input → List SE) (preserves : ∀ i, PreservesModels (source i) (emit i)) :
    SoundChecker (fun i => (room A).Unsatisfiable ((source i).refutation Smt.Uflia.Convention.neg))
      (fun _ => List UInt8) where
  check i proof := assertionsChecker.check (emit i) proof
  sound {p e} h := (reduction source emit preserves).sound p
    (fun _ hq => (Set.mem_singleton_iff.mp hq).symm ▸ assertionsChecker.sound (e := e) h)

end Silmaril.ProofFormats.Alethe.Convention
