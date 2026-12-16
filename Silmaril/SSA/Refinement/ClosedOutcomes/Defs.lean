module

public import Silmaril.SSA.DeadlockOutcomes.Open.Thms
public import Silmaril.SSA.Refinement.LocalOutcomes.Compatibility.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.6, 4.12
at `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
Silmaril adapts his SC `Thread/PoolClosed3–6` simulation to validity on runs.
-/

@[expose] public section

namespace SSA.Refinement.ClosedOutcomes

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- An action with a defined but empty outcome set is reachable on the
whole machine state. A scheduler can select it even with enabled siblings. -/
def ReachesEmpty (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (g : Part 𝔸 W Fml) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) : Prop :=
  ∃ B K τ z, RunG M sem g D σ B K τ ∧ FitsAt sem τ g z ∧ DeadlockOutcomes.EmptyAction M τ z.1

end SSA.Refinement.ClosedOutcomes
