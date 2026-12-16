module

public import Silmaril.SSA.SignatureRestriction.Pool.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.Total

/-! Ordinal stages of safety with levels and precise release. -/

public section

namespace SSA.SignatureRestriction

open Nom SepAlg Pool Machine
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] [Nominal 𝔸 X] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

variable {Q : PostT 𝔸 W F X} {Sp : PostP 𝔸 W F} {tot : Prop} {lvl : F → ℕ}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F}
  {m : WithTop ℕ} {O : Finset ℕ} {α : Ordinal.{u}}

/-- Even the ordinal stage is unchanged, for both modes and every lockset. -/
theorem stage_iff : (M.restrict f).SafeDTORev tot sem lvl α Q Sp D c p m O ↔
    Supports (↑D : Set 𝔸) c ∧ M.SafeDTORev tot sem lvl α Q Sp D (Tree.relabel f hf c) p m O :=
  Proofs.stage_iff hf

theorem total_iff : (M.restrict f).SafeDTotRev tot sem lvl Q Sp D c p m O ↔
    Supports (↑D : Set 𝔸) c ∧ M.SafeDTotRev tot sem lvl Q Sp D (Tree.relabel f hf c) p m O :=
  Proofs.total_iff hf

end SSA.SignatureRestriction
