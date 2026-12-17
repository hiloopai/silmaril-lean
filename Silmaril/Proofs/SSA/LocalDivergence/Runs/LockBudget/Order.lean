module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Approx
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Flip
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Cuts

/-!
# Open comparison for all four remaining clauses

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

variable {E : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit} {D : Finset ℕ} {q z : E.Q}
  {t : ℕ} {T : Tbl ℕ (Heap ℕ) (thr ℕ).Fml} {o : Option (thr ℕ).Fml}
variable [MulAction (FinPerm ℕ) E.Q]

/-- The two inputs have exactly the same four other observations,
including the precise observer endpoint and joint stuckness. -/
theorem agree (sub : names ⊆ D) (start : Start E D T t (share false) o q)
    (fit : Fits (thr ℕ).sem (Cfg.one T t (run (.count 0)) (share false) o) (E.part q)) :
    let c := Cfg.one T t (run .extra) (share false) o
    let d := Cfg.one T t (run (.count 0)) (share false) o
    (∀ ρ z, Ends (model ℕ).Mt (thr ℕ).sem E D c q ρ z ↔ Ends (model ℕ).Mt (thr ℕ).sem E D d q ρ z) ∧
    (∀ z, Covers (model ℕ).Mt (thr ℕ).sem E D c q z ↔ Covers (model ℕ).Mt (thr ℕ).sem E D d q z) ∧
    (∀ z, DivAt (model ℕ).Mt (thr ℕ).sem E D c q z ↔ DivAt (model ℕ).Mt (thr ℕ).sem E D d q z) ∧
    (∀ z, StuckAt (model ℕ).Mt (thr ℕ).sem E D c q z ↔ StuckAt (model ℕ).Mt (thr ℕ).sem E D d q z) := by
  have toCut := fun n => (prelude sub start fit n).reach
  have back := Sys.Reach.step (advance sub start fit extra_eq false)
  refine ⟨fun _ _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
  · rintro ⟨empty, V, r⟩
    obtain ⟨n, _, h, stop⟩ := cut_reach_one fallback r
    rw [stop empty] at h
    exact ⟨empty, V, (toCut n).trans h⟩
  · rintro ⟨empty, V, h⟩
    exact ⟨empty, V, back.trans h⟩
  · rintro ⟨V, _, r⟩
    obtain ⟨n, ρ, h, _⟩ := cut_reach_one fallback r
    exact ⟨V, ρ, (toCut n).trans h⟩
  · rintro ⟨V, ρ, h⟩
    exact ⟨V, ρ, back.trans h⟩
  · intro yes
    obtain ⟨n, all⟩ := Pool.RunLimit.CutProofs.divAt_cut idle (fits_one_iff.mp fit) yes
    obtain ⟨V, ρ, h, inf⟩ := all n le_rfl
    exact ⟨V, ρ, (toCut n).trans h, inf⟩
  · rintro ⟨V, ρ, h, inf⟩
    exact ⟨V, ρ, back.trans h, inf⟩
  · intro yes
    obtain ⟨n, V, ρ, h, live, dead⟩ := stuck_cut fallback yes
    exact ⟨V, ρ, (toCut n).trans h, live, dead⟩
  · rintro ⟨V, ρ, h, live, dead⟩
    exact ⟨V, ρ, back.trans h, live, dead⟩

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
