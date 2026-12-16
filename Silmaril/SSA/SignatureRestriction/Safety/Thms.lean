module

public import Silmaril.SSA.SignatureRestriction.Order.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.Safety

/-! Safety with precise release. Reflection needs support at the root only. -/

public section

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

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W F)} {Sp : Finset 𝔸 → Set (Part 𝔸 W F)}
  {D : Finset 𝔸} {c d : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F}

theorem safe (h : (M.restrict f).SafeDRev sem Q Sp D c p) :
    M.SafeDRev sem Q Sp D (Tree.relabel f hf c) p :=
  Proofs.safe hf h

theorem safe_back (hc : Supports (↑D : Set 𝔸) c)
    (h : M.SafeDRev sem Q Sp D (Tree.relabel f hf c) p) :
    (M.restrict f).SafeDRev sem Q Sp D c p :=
  Proofs.safe_back hf hc h

/-- Exact safety criterion for a possibly many-to-one change of action signatures. -/
theorem safe_iff : (M.restrict f).SafeDRev sem Q Sp D c p ↔
    Supports (↑D : Set 𝔸) c ∧ M.SafeDRev sem Q Sp D (Tree.relabel f hf c) p :=
  Proofs.safe_iff hf

/-- The two root supports are the exact extra conditions for safe order. -/
theorem le_iff : LeSRev (M.restrict f) sem Sp D c d p ↔
    Supports (↑D : Set 𝔸) c ∧ Supports (↑D : Set 𝔸) d ∧
    LeSRev M sem Sp D (Tree.relabel f hf c) (Tree.relabel f hf d) p :=
  Proofs.le_iff hf

end SSA.SignatureRestriction
