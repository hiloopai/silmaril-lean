module

public import Silmaril.SSA.Refinement.Observations.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRoLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Thms

/-!
# A blocked base action in a named pool

New examples using Neel Krishnaswami’s `Machine.DetCounter` from *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Observations.Examples

open Pool SepAlg
open scoped ProdAlg
open Machine.DetCounter (sig)

abbrev World := Machine.DetCounter.Tok.{0}
abbrev Program := Tree (thrSigF ℕ PUnit sig).R PUnit
abbrev Config := Cfg ℕ sig World PUnit PUnit

local instance tokens : SepAlg (Tok ℕ PUnit) :=
  (inferInstance : NomSepAlg ℕ (Tok ℕ PUnit)).toSepAlg

local instance parts : SepAlg (Part ℕ World PUnit) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ World PUnit)).toSepAlg

/-- The only formula denotes the empty resource, a precise lock invariant. -/
noncomputable def sem : PUnit → Set (Part ℕ World PUnit) := fun _ => {emp}

/-- Hold the unique base token. Any fitting frame has no base token. -/
noncomputable def owned : Part ℕ World PUnit := (.held, emp)

/-- No environment moves or extra resources. -/
noncomputable abbrev idle := Pool.Env.still PUnit (emp : Part ℕ World PUnit)

/-- Attempt to take the unique token before continuing. -/
noncomputable def wait (d : Program) : Program :=
  Tree.node ⟨.inl .take, PUnit.unit⟩ fun _ => d

/-- Add a result of a finished sibling, with no resources, to a live singleton. -/
noncomputable def withResult (d : Program) : Config :=
  (Cfg.one Tbl.nil 0 d owned none).putOut 1 PUnit.unit emp

/-- Inspect an unreachable continuation, but only when a result is present.
This test is deliberately not closed under putting siblings in the environment. -/
def outTest : Test ℕ sig World PUnit PUnit :=
  fun σ disabled => disabled ∧ σ.out.dom ≠ ∅ ∧ σ.pool.val 0 = some (wait ⊥, owned)

/-- Allocate a lock with the empty invariant, destroy it and return unit. -/
noncomputable def temporary : Program :=
  newlockN PUnit.unit fun ℓ => destroyN ℓ (Tree.ret PUnit.unit)

end SSA.Refinement.Observations.Examples
