module

public import Silmaril.Cerberus.Bmc.InitializedThreads.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedBlocking

open Core Preexec PreexecCat CoreVariadic InitializedPointers InitializedThreads
open Silmaril.Logic.Smt

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

/-- Blocking only consults event metadata, locations and witness choices.
Scalar cells do not affect these observations. -/
def candidate {n : Nat} (x : WitnessSmt.Fixed n) (w : WitnessSmt.Choices n) : ConcreteRC11.Candidate n :=
  ⟨x.event, x.sameLoc, w.rf, w.clock, x.value⟩

/-- The relation list before transporting it to original action IDs; this
is the generic blocking mask (not the report's initial-hiding mask). -/
def pairs (pre : Preexecution σ) (v : σ) (x : WitnessSmt.Fixed (ids pre).length)
    (old : WitnessSmt.Choices (ids pre).length) (display : Bool) (r : Cat.BaseRel) :
    List (Vertex pre × Vertex pre) :=
  GenericExtraction.blockingPairs pre v (candidate x old) display r

/-- Guard equality is constant true for old displayed events at fixed
valuation. The asserted term negates the remaining positive conjunction. -/
def clause (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (old : WitnessSmt.Choices (ids p.metadata.preexec).length) (display : Bool) : Term :=
  let x := p.fixed v (observations c flags) loc
  let pre := p.metadata.preexec
  CatSmt.neg (FiniteGuarded.and
    (CatSmt.allTerms ((pairs pre v x old display .rf).map (fun (a, b) => WitnessSmt.rawRf x a b)))
    (CatSmt.allTerms ((pairs pre v x old display .co).map (fun (a, b) => WitnessSmt.rawCo x a b))))

/-- Compile the clause for a decoded choice at the checked location, rather
than accepting any caller-chosen location matrix. This does not check SAT. -/
def decodeClause (c : Projection p env t) (flags : Flags p) (v : σ) (ρ : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ) (display : Bool) : Option Term :=
  (p.location (observations c flags)).map fun loc => clause c flags v loc (WitnessSmt.decode ρ hr) display

/-- Retaining the old positive observations is enough to get blocked; this
is not equality of footprints or of executions. -/
def Retains (old next : GenericExtraction.BlockingFootprint) : Prop :=
  old.guardTrue ⊆ next.guardTrue ∧ old.rfTrue ⊆ next.rfTrue ∧ old.coTrue ⊆ next.coTrue

end Silmaril.Cerberus.Bmc.InitializedBlocking
