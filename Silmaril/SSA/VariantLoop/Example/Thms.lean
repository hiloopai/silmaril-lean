module

public import Silmaril.SSA.VariantLoop.Example.Defs
public import Silmaril.SSA.VariantLoop.Rule.Thms
public import Silmaril.SSA.UniformTotal.Example.Thms
import Silmaril.Proofs.SSA.VariantLoop.Split

/-! # When can two variant slices use the same tree?

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` (O1). See `NOTICES/KrishnaswamiSSA`. -/

public section
noncomputable section
namespace SSA.Pool.VariantLoop.Example
open Designated Designated.Ref Designated.SC Designated.SC.Std Nom TotalBounds
open TotalBounds.Example (T K Γ holding before)
open scoped Pointwise ProdAlg

variable (ℓ : ℕ) (γ : (model ℕ).env Γ)

/-- Strict inclusion, genuine overlap and different round witnesses. -/
theorem overlap :
    holding ℓ higher ∈ slice ℓ 1 beginPhase ∧ holding ℓ higher ∈ slice ℓ 2 beginPhase ∧
      holding ℓ before ∉ slice ℓ 1 beginPhase ∧ holding ℓ before ∈ slice ℓ 2 beginPhase ∧
      upper ℓ 1 beginPhase ≠ upper ℓ 2 beginPhase :=
  Proofs.overlap ℓ

theorem covered : (plan ℓ).Covers (slice ℓ) := Proofs.covered ℓ

theorem rounds : (plan ℓ).Rounds {ℓ} step (goal ℓ) (slice ℓ) := Proofs.rounds ℓ

/-- Works even for the union over all natural indices. -/
theorem uniform (x : (model ℕ).lab Phase) :
    Uniform (goal ℓ) ({ℓ} ∪ supp x) (Tree.dagger step x) {q | ∃ n, q ∈ slice ℓ n x} :=
  Proofs.uniform ℓ x

/-- At ceiling one the subject does not meet its own total post. -/
theorem not_self (D : Finset ℕ) :
    ¬ Bounds (goal ℓ) D (Tree.dagger step beginPhase) (Tree.dagger step beginPhase) (holding ℓ before) :=
  Proofs.not_self ℓ D

theorem at_entry (v : T.parts.ty Ghost) (x : (model ℕ).lab Phase) :
    entry.at (γ, v) x = slice γ.2 (rank v) x :=
  Proofs.at_entry γ v x

theorem body_den : body.den γ = step := Proofs.body_den γ

theorem loop_den : loop.den γ beginPhase = Tree.ret () := Proofs.loop_den γ

theorem wf : WellFounded less := Nat.lt_wfRel.wf.onFun (f := rank)

theorem body_total : Lab bodyPost body.wkG entry := Proofs.body_total

theorem exit_total : Lab finish (CTm.stoup (ξ := Comp.all Γ)) finish := Proofs.exit_total

/-- Just three numerical indices suffice even though the full ghost
type includes names and arbitrarily large numbers. -/
theorem cover : Cover entry less γ indices := Proofs.cover γ

theorem loop_total : Lab finish loop entry.ex := Proofs.loop_total

theorem tree_begin :
    (plan ℓ).tree 2 beginPhase = releaseN ℓ (acquireN ℓ (Tree.ret ())) :=
  Proofs.tree_begin ℓ

/-- A specific upper tree, the same for both holdings and every reservation. -/
theorem common {q : LPart ℕ (Heap ℕ) T.Fml} (h : q ∈ entry.ex.at γ beginPhase)
    (D : Finset ℕ) (hd : supp γ ∪ supp beginPhase ⊆ D) (hp : supp q.1 ⊆ D) :
    Bounds (finish.at γ) D (loop.den γ beginPhase) (releaseN γ.2 (acquireN γ.2 (Tree.ret ()))) q :=
  Proofs.common γ h D hd hp

/-! ## Isolating the two coverage tests -/

/-- In the one-round example all indices are public and feedback is covered. -/
theorem one_round_feedback (o : Obs) :
    Feedback (TotalBounds.Example.entry o) TotalBounds.Example.decrease γ Set.univ :=
  Proofs.one_round_feedback o γ

theorem one_round_no_entry {o : Obs} (h : o ≠ before) (x : (model ℕ).lab K) :
    ¬ ∃ n, (TotalBounds.Example.entry o).ex.at γ x ⊆ (TotalBounds.Example.entry o).at (γ, n) x :=
  Proofs.one_round_no_entry h γ x

namespace Split

/-- At the first phase both holdings start in the same slice. -/
theorem entry_two : entry.ex.at γ beginPhase = entry.at (γ, .num 2) beginPhase :=
  Proofs.entry_two γ

theorem body_total : Lab bodyPost body.wkG entry := Proofs.body_total

theorem exit_total : Lab out (CTm.stoup (ξ := Comp.all Γ)) out := TotalBounds.Example.handler_total high

/-- The feedback slices cannot be covered even by an arbitrary ghost. -/
theorem no_feedback :
    ¬ ∃ t, ∀ m, less m (.num 2) → ∀ q ∈ entry.at (γ, m) endPhase, q ∈ entry.at (γ, t) endPhase :=
  Proofs.no_feedback γ

/-- Fixing even the initial ghost fails to produce a uniform upper tree. -/
theorem no_bound :
    ¬ Uniform (out.at γ) (supp γ ∪ supp beginPhase) (loop.den γ beginPhase) (entry.at (γ, .num 2) beginPhase) :=
  Proofs.no_bound γ

end Split
end SSA.Pool.VariantLoop.Example
