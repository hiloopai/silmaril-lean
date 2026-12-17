module

public import Silmaril.SSA.SameToken.Iteration.Defs
public import Silmaril.SSA.UniformTotal.Example.Thms
import Silmaril.Proofs.SSA.SameToken.Iteration

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.SameToken.Iteration

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open SameToken.Example (T K input region probe post)
open TotalBounds.Example (Bit decrease)
open scoped Pointwise ProdAlg

noncomputable section

/-- The actual fixed point does the read once and calls the identity handler. -/
theorem loop_den (γ : (model ℕ).env Γ) (e : (model ℕ).lab J) :
    loop.den γ e = probe γ.2 γ.1.2 :=
  Proofs.loop_den γ e

/-- Hiding the ghost admits exactly the two alternative whole locks. -/
theorem hidden (γ : (model ℕ).env Γ) (e : (model ℕ).lab J) :
    entry.ex.at γ e = {input γ.2 γ.1.2 zero (.num 0)} ∪ {input γ.2 γ.1.2 zero (.num 1)} :=
  Proofs.hidden γ e

/-- The semantic total premise for the ghost-weakened round. -/
theorem body_total : Lab roundPost body.wkG entry :=
  Proofs.body_total

/-- The semantic total premise for the exit handler. -/
theorem handler_total : Lab result handler result :=
  Proofs.handler_total

/-- The round has full run effects, including the exit-label test. -/
theorem body_effect : V4b3f8f5b.SC.CEffLabR roundPost body.wkG entry :=
  Proofs.body_effect

/-- The handler has the run effects of its entry. -/
theorem handler_effect : V4b3f8f5b.SC.CEffLabR result handler result :=
  Proofs.handler_effect

/-- The loop keeps its run effects even after hiding the ghost. -/
theorem loop_effect : V4b3f8f5b.SC.CEffLabR result loop entry.ex :=
  Proofs.loop_effect

/-- The loop has pointwise witnesses but fails uniform totality at every
environment and argument, even with the same exact token. -/
theorem loop_separation (γ : (model ℕ).env Γ) (e : (model ℕ).lab J) :
    let s := supp γ ∪ supp e
    Pointwise (T := T) (result.at γ) s (loop.den γ e) (entry.ex.at γ e) ∧
      ¬ Uniform (T := T) (result.at γ) s (loop.den γ e) (entry.ex.at γ e) :=
  Proofs.loop_separation γ e

/-- The uniform reading of the total loop rule fails on compatible holdings. -/
theorem not_loop : ¬ Lab result loop entry.ex :=
  Proofs.not_loop

end
end SSA.Pool.SameToken.Iteration
