module

public import Silmaril.SSA.SignatureRestriction.Pool.Thms
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Relabel.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeTot.Thms

import Silmaril.Proofs.SSA.SignatureRestriction.RA.Total

/-! Ordinal stages of RA safety with levels and precise release. -/

public section

namespace SSA.SignatureRestriction.Viewed

open Nom SepAlg Pool Machine RAV
open scoped ProdAlg

variable {𝔸 W F X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] [Nominal 𝔸 X] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 (U.withView 𝔸) W} {sem : RSem 𝔸 W F}

variable {Q : RPostQT 𝔸 W F X} {Sp : RPostST 𝔸 W F} {tot : Prop} {lvl : F → ℕ}
  {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F}
  {m : WithTop ℕ} {O : Finset ℕ} {α : Ordinal.{0}}

/-- Even the ordinal stage is unchanged, for both modes and every lockset. -/
theorem stage_iff : RSafeDTO (M.restrict f.withView) tot sem lvl α Q Sp D V c p m O ↔
    Supports (↑D : Set 𝔸) c ∧ RSafeDTO M tot sem lvl α Q Sp D V (Tree.relabel f hf c) p m O :=
  Proofs.stage_iff hf

theorem total_iff : RSafeDTot (M.restrict f.withView) tot sem lvl Q Sp D V c p m O ↔
    Supports (↑D : Set 𝔸) c ∧ RSafeDTot M tot sem lvl Q Sp D V (Tree.relabel f hf c) p m O :=
  Proofs.total_iff hf

end SSA.SignatureRestriction.Viewed
