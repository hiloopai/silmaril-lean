module

public import Silmaril.Cerberus.Bmc.CoreSingleInput.Smt.Defs
public import Silmaril.Cerberus.Bmc.CoreSingleInput.Thms
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Proofs.Cerberus.Bmc.CoreSingleInput.Smt.Correctness

public section
namespace Silmaril.Cerberus.Bmc.CoreSingleInput.Smt

open Core Preexec PreexecSmt Core.Dynamics Silmaril.Logic.Smt

variable {M : MemoryModel} {a : Type}
  {leaf : CoreAdapter.Path → Core.Action M a BaseType Sym → Option CoreAdapter.Leaf}
  {input bound : Sym} {letAnn rhsAnn symAnn patAnn : List Annot} {body : Expr M a BaseType Sym}
  {deps : DependencyCandidates} {p : Preexecution (Fin 1 → Bool)}
  {metadata : (p : Preexecution (Fin 1 → Bool)) → Metadata p}

/-- On a successful scoped lowering, satisfiability means that a valuation
realized by the local concrete let and a finite RF/clock witness pass the
base and pinned ordinary RC11 checks. -/
theorem sat_iff
    (h : lower leaf (negatedLet input bound letAnn rhsAnn symAnn patAnn body) deps = some (input, p))
    (distinct : input.key ≠ bound.key) (file : Program) (fuel : Nat) (hf : 2 ≤ fuel) :
    ∃ s, lowerScript leaf (negatedLet input bound letAnn rhsAnn symAnn patAnn body) deps metadata = some s ∧
      (s.Sat ↔ ∃ (v : Fin 1 → Bool) (w : WitnessSmt.Choices (ids p).length),
        ConcretePair input bound rhsAnn symAnn patAnn file fuel (v 0) (!(v 0)) ∧
        WitnessSmt.Passes ((metadata p).fixed v) w) :=
  Proofs.Cerberus.Bmc.CoreSingleInput.Smt.sat_iff h distinct file fuel hf

/-- A satisfying model gives one such feasible valuation and decodes its own
selectors and clocks at that same valuation. -/
theorem decode_of_holds
    (h : lower leaf (negatedLet input bound letAnn rhsAnn symAnn patAnn body) deps = some (input, p))
    (distinct : input.key ≠ bound.key) (file : Program) (fuel : Nat) (hf : 2 ≤ fuel)
    {s : Script} (hs : lowerScript leaf (negatedLet input bound letAnn rhsAnn symAnn patAnn body) deps
      metadata = some s) {ρ : Model} (hm : s.Holds ρ) :
    ∃ (v : Fin 1 → Bool) (hr : @WitnessSmt.InRange (ids p).length ρ),
      ConcretePair input bound rhsAnn symAnn patAnn file fuel (v 0) (!(v 0)) ∧
      WitnessSmt.Represents ρ (WitnessSmt.decode ρ hr) ∧
      WitnessSmt.Passes ((metadata p).fixed v) (WitnessSmt.decode ρ hr) :=
  Proofs.Cerberus.Bmc.CoreSingleInput.Smt.decode_of_holds h distinct file fuel hf hs hm

end Silmaril.Cerberus.Bmc.CoreSingleInput.Smt
