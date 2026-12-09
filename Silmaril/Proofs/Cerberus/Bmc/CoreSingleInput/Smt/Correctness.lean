module

public import Silmaril.Cerberus.Bmc.CoreSingleInput.Smt.Defs
public import Silmaril.Cerberus.Bmc.CoreSingleInput.Thms
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.CoreSingleInput.Smt

open Silmaril.Cerberus Core Core.Dynamics Bmc.Preexec Bmc.PreexecSmt Bmc.CoreSingleInput
open Bmc.CoreSingleInput.Smt Silmaril.Logic Silmaril.Logic.Smt

variable {M : MemoryModel} {a : Type}
  {leaf : Bmc.CoreAdapter.Path → Core.Action M a BaseType Sym → Option Bmc.CoreAdapter.Leaf}
  {input bound : Sym} {letAnn rhsAnn symAnn patAnn : List Annot} {body : Expr M a BaseType Sym}
  {deps : DependencyCandidates} {p : Preexecution (Fin 1 → Bool)}
  {metadata : (p : Preexecution (Fin 1 → Bool)) → Metadata p}

private theorem feasible (distinct : input.key ≠ bound.key) (file : Program)
    (fuel : Nat) (hf : 2 ≤ fuel) (v : Fin 1 → Bool) :
    ConcretePair input bound rhsAnn symAnn patAnn file fuel (v 0) (!(v 0)) :=
  (concrete_pair_iff input bound distinct rhsAnn symAnn patAnn file fuel hf _ _).mpr ⟨v, rfl, rfl⟩

theorem sat_iff
    (h : lower leaf (negatedLet input bound letAnn rhsAnn symAnn patAnn body) deps = some (input, p))
    (distinct : input.key ≠ bound.key) (file : Program) (fuel : Nat) (hf : 2 ≤ fuel) :
    ∃ s, lowerScript leaf (negatedLet input bound letAnn rhsAnn symAnn patAnn body) deps metadata = some s ∧
      (s.Sat ↔ ∃ (v : Fin 1 → Bool) (w : Bmc.WitnessSmt.Choices (ids p).length),
        ConcretePair input bound rhsAnn symAnn patAnn file fuel (v 0) (!(v 0)) ∧
        Bmc.WitnessSmt.Passes ((metadata p).fixed v) w) := by
  refine ⟨_, by simp [lowerScript, h], (FiniteValuations.sat_boolDomain_iff (metadata p)).trans ?_⟩
  exact ⟨fun ⟨v, w, hw⟩ => ⟨v, w, feasible distinct file fuel hf v, hw⟩,
    fun ⟨v, w, _, hw⟩ => ⟨v, w, hw⟩⟩

theorem decode_of_holds
    (h : lower leaf (negatedLet input bound letAnn rhsAnn symAnn patAnn body) deps = some (input, p))
    (distinct : input.key ≠ bound.key) (file : Program) (fuel : Nat) (hf : 2 ≤ fuel)
    {s : Script} (hs : lowerScript leaf (negatedLet input bound letAnn rhsAnn symAnn patAnn body) deps
      metadata = some s) {ρ : Model} (hm : s.Holds ρ) :
    ∃ (v : Fin 1 → Bool) (hr : @Bmc.WitnessSmt.InRange (ids p).length ρ),
      ConcretePair input bound rhsAnn symAnn patAnn file fuel (v 0) (!(v 0)) ∧
      Bmc.WitnessSmt.Represents ρ (Bmc.WitnessSmt.decode ρ hr) ∧
      Bmc.WitnessSmt.Passes ((metadata p).fixed v) (Bmc.WitnessSmt.decode ρ hr) := by
  have eq : FiniteValuations.script (metadata p) (boolDomain 1) = s := by
    simpa [lowerScript, h] using hs
  obtain ⟨v, _, hv⟩ := (FiniteValuations.holds_iff (metadata p) (boolDomain 1) ρ).mp (eq.symm ▸ hm)
  obtain ⟨hr, represents, passes⟩ := Bmc.WitnessSmt.decode_of_holds hv
  exact ⟨v, hr, feasible distinct file fuel hf v, represents, passes⟩

end Silmaril.Proofs.Cerberus.Bmc.CoreSingleInput.Smt
