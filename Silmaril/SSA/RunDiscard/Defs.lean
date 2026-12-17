module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Term.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Defs

/-! Neel Krishnaswami's lock counterexample to the discard field of
`lean/SSA/SC/Conc/EqPoolRunsLaw.lean` at `3e4adae77e3afa317270ccc6437a6a327a5cf402`.
See *ssa-v2*, refinement §4.15. Independent Silmaril formalization, 17 December 2026. -/

@[expose] public section

namespace SSA.RunDiscard

open Nom SepAlg Pool Designated Designated.Ref
open scoped Pointwise ProdAlg

/-- Allocate a fresh lock, destroy it immediately and diverge. -/
noncomputable def lockThenBot {A F : Type} {S : ActSig} (R : F) : Tree (thrSigF A F S).R PUnit :=
  newlockN R fun ℓ => destroyN ℓ ⊥

namespace Standard
open Designated.SC.Std
variable (A : Type) [DecidableEq A] [Infinite A]

/-- Protect the empty part at level zero. -/
def emptyInvariant : (thr A).Fml := ⟨.emp, 0⟩

/-- The prefix in the standard heap counterexample. -/
noncomputable def tree : (thr A).Tr PUnit := lockThenBot (emptyInvariant A)

end Standard
end SSA.RunDiscard
