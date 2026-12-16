module

public import Silmaril.SSA.Refinement.UniformReserve.Execution.Defs
import Silmaril.Proofs.SSA.Refinement.UniformReserve.Execution

/-!
# An infinite fork and join execution beside a still observer

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve.Repeat

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open ForgetLocation (Label void loc erase exit repeatUnit)
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

/-- One round of the actual term forks an empty child and joins it before the same feedback. -/
theorem unfoldSource (x : ℕ) :
    loopL.den () x = Tree.node ⟨.inr .fork, (emptyFormula x, emptyFormula x)⟩
      (fjK (fun e : PEmpty => e.elim) (Tree.ret ()) (loopL.den () x)) :=
  Proofs.unfoldSource x

/-- Three autonomous pool steps restore the parent and strictly increase the known names. -/
theorem cycle (tid x : ℕ) (D : Finset ℕ) :
    ∃ G, D ⊂ G ∧ ∃ s t, system.step (D, parent tid x, .unit) s ∧
      system.step s t ∧ system.step t (G, parent tid x, .unit) :=
  Proofs.cycle tid x D

/-- A single infinite run with unboundedly many known names, including on an empty heap. -/
theorem infiniteSteps (tid x : ℕ) (D : Finset ℕ) :
    ∃ G : ℕ → Finset ℕ, G 0 = D ∧ StrictMono G ∧
      ∀ n, ∃ s t, system.step (G n, parent tid x, .unit) s ∧
        system.step s t ∧ system.step t (G (n + 1), parent tid x, .unit) :=
  Proofs.infiniteSteps tid x D

/-- This witness of autonomous divergence uses steps throughout. -/
theorem sourceDiv (tid x : ℕ) (D : Finset ℕ) : system.Div (D, parent tid x, .unit) :=
  Proofs.sourceDiv tid x D

/-- The other loop instead starts with its only thread at bottom. -/
theorem targetBot (x : ℕ) : loopR.den () x = ⊥ := (ForgetLocation.divergent x).2

end SSA.Designated.SC.Std.UniformReserve.Repeat
