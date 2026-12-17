module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazyBack.Defs

/- Independent Silmaril proofs (2026-12-17) for Neel Krishnaswami's
   ssa-v2 §4.15 at 2a3fbcd13e38ad185ed8acbcb285670799c42afa.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V2a3fbcd1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} {S : ActSig.{u}} {W Fml Y Z Q : Type u}

/-- The pending stand-ins are distinct from both coordinates of every past binding. -/
def LzSt.boundApart (x : LzSt 𝔸 S W Fml Y Q) : Prop :=
  ∀ b ∈ x.bound, b.1 ∉ x.wait ∧ b.2 ∉ x.wait

end SSA.V2a3fbcd1.SC.Pool
