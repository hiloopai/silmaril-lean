module

public import Silmaril.SSA.SameToken.Read.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Defs

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Pool.SameToken.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open scoped Pointwise ProdAlg

noncomputable section

/-- A closed prefix allocates the cell and then the whole lock. -/
def allocateProbe (i : ℕ) : T.Tr ((model ℕ).lab K) :=
  Tree.node (⟨.inl (.inl SSA.Std.SEOpD16.alloc), Val.num i⟩ : (thrSigF ℕ T.Fml (model ℕ).sig).Act)
    fun a => newlockN (protects a (.num i)) (fun ℓ => probe ℓ a)

/-- The table contains a single free lock with the allocated cell inside. -/
def table (ℓ a i : ℕ) : Tbl ℕ (Heap ℕ) T.Fml :=
  Tbl.nil.lkIns ℓ (protects a (.num i), .free (SSA.Std.statePart (Heap.single a (.num i))))

end
end SSA.Pool.SameToken.Example
