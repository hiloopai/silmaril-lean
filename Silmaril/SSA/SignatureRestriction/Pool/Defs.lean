module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.Relabel.Thms

/-! Relabel only the live trees of Neel Krishnaswami's open SC pool. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] [Nominal 𝔸 X] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

/-- Keep the ids, all parts, table, tokens, outbox and rest. -/
noncomputable def pool (σ : Cfg 𝔸 S W F X) : Cfg 𝔸 U W F X :=
  ⟨σ.toTbl, FMap.mapVal (fun cp => (Tree.relabel f hf cp.1, cp.2)) σ.pool,
    σ.tok, σ.out, σ.rest⟩

end SSA.SignatureRestriction
