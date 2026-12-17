module

public import Silmaril.SSA.KrishnaswamiForkRuns.Std.EqPoolRunsFork.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRunsFork.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std _root_.SSA.V4b3f8f5b.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The three laws of `fork` with their premises on runs, at the standard model.** -/
theorem poolForkLawsRuns_std : Ref.PoolForkLawsRuns (thr 𝔸) (eff 𝔸) :=
  Ref.poolForkLawsRuns SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    not_blocked (eff 𝔸)

end SSA.V4b3f8f5b.SC.Std

namespace SSA.SC.Std
export _root_.SSA.V4b3f8f5b.SC.Std (poolForkLawsRuns_std)
end SSA.SC.Std
