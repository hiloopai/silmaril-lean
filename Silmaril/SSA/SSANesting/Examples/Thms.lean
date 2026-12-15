module

public import Silmaril.SSA.SSANesting.Examples.Defs
import Silmaril.Proofs.SSA.SSANesting.Examples.Diagrams
import Silmaril.Proofs.SSA.SSANesting.Examples.Programs

/-! Examples and counterexamples for Neel Krishnaswami’s §3.6. -/

public section

namespace SSA.Ord.NestingExamples

open Flow

/-- (N2) fails for the full table when two incomparable blocks bind names used by a dead one. -/
theorem unreachable_fork :
    fork.UseFresh ∧ fork.Nesting ∧ ¬ fork.Reach (some 2) ∧ ¬ ∃ D, fork.Derives D :=
  Proofs.unreachable_fork

/-- (N4) The least and greatest derivations really can differ on the chain main → a → b. -/
theorem different_trees :
    chain.SDom (some 0) (some 1) ∧ ¬ chain.Nests (some 0) (some 1) ∧
      chain.Derives chain.nestingTree ∧ chain.nestingTree 1 = none ∧
      ∃ T, chain.Derives T ∧ (∀ b, chain.IsIdom (T b) b) ∧ T 1 = some 0 :=
  Proofs.different_trees

/-- (N4) The two ancestry inclusions alone do not enforce the jump premise. -/
theorem invalid_intermediate :
    longer.Nesting ∧ Rooted middle ∧
      (∀ p b, (p = none ∨ longer.Nests p (some b)) → SAnc middle p (some b)) ∧
      (∀ p b, SAnc middle p (some b) → longer.SDom p (some b)) ∧
      ¬ longer.Derives middle :=
  Proofs.invalid_intermediate

/-- (N3) Irreflexivity cannot be dropped for unreachable blocks. -/
theorem dead_cycle :
    cycle.UseFresh ∧ cycle.live none ⊆ cycle.inp ∧ cycle.Consistent ∧
      cycle.Nests (some 0) (some 0) ∧ ¬ cycle.Nesting :=
  Proofs.dead_cycle

/-- Local typing, exact jumps and (N) permit a self-use. The program has only main. -/
theorem freshness_needed :
    selfUseProg.Exact ∧ (∀ b, selfUse.flow.Reach (some b)) ∧ selfUse.flow.Nesting ∧
      ¬ selfUse.flow.UseFresh ∧ ¬ ∃ D, selfUse.Derives (fun _ => True) D :=
  Proofs.freshness_needed

theorem selfUse_rejected : selfUse.checkNesting = false :=
  Proofs.selfUse_rejected

end SSA.Ord.NestingExamples

namespace SSA.Ord.Example

open Flow

theorem all_reachable (b : iface.KLab all) : (iface.flowOn all).Reach (some b) :=
  Proofs.all_reachable b

/-- On the program of §3.4 every derivation has the displayed parent function. -/
theorem unique_tree {D : iface.KLab all → Option (iface.KLab all)}
    (hd : iface.Derives all D) : D = par :=
  Proofs.unique_tree hd

/-- (N4) The nesting and dominator trees coincide in §3.4. -/
theorem coincident_trees : (iface.flowOn all).nestingTree = par ∧
    ∀ b, (iface.flowOn all).IsIdom (par b) b :=
  Proofs.coincident_trees

/-- Run the typed checker and both parent searches on the cyclic program. -/
theorem computed_tree :
    iface.checkNesting = true ∧ iface.findNestParent loop = some none ∧
      iface.findNestParent body = some (some loop) :=
  Proofs.computed_tree

end SSA.Ord.Example
