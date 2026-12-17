module

public import Silmaril.SSA.SignatureRestriction.Segment.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms

import Silmaril.Proofs.SSA.SignatureRestriction.Effects.Segment

/-! Transport the three standard segment predicates of Neel Krishnaswami. -/

public section

namespace SSA.SignatureRestriction

open Nom SepAlg Machine
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] [Nominal 𝔸 X] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {D : Finset 𝔸} {w w' : W}

variable {t : Tree (thrSigF 𝔸 F S).R X} (hE : M.Equivariant) (hI : M.NoInvent)
  (hW : NomSepAlg.W1 𝔸 W)

local notation "Src" => Tree.End 𝔸 F S X
local notation "Dst" => Tree.End 𝔸 F U X
local notation "im" => Tree.relabel f hf
local notation "L" => M.restrict f

include hE hI hW

/-- Nonblocking beside every named environment. The reverse simulation reaches
the very same observer state. The forward one transfers its completion. -/
theorem psiNb (ht : Supports (↑D : Set 𝔸) t) (h : (L).psiNb Src D (Tree.cut t) w) :
    M.psiNb Dst D (Tree.cut (im t)) w :=
  Proofs.psiNb hf hE hI hW ht h

/-- Equality of bound outcomes is preserved by the equivariant map of ends.
The map need not be injective on the suspended continuations. -/
theorem psiDet (ht : Supports (↑D : Set 𝔸) t) (h : (L).psiDet Src D (Tree.cut t) w) :
    M.psiDet Dst D (Tree.cut (im t)) w :=
  Proofs.psiDet hf hE hI hW ht h

/-- Read-only agreement with bottom or a return in every frame. -/
theorem psiRo (ht : Supports (↑D : Set 𝔸) t) (h : (L).psiRo Src D (Tree.cut t) w) :
    M.psiRo Dst D (Tree.cut (im t)) w :=
  Proofs.psiRo hf hE hI hW ht h

omit hE hI hW in
/-- Every target segment end comes from a source end with exactly the
same known names and part. The reply map preserves support. -/
theorem segEnd_back (ht : Supports (↑D : Set 𝔸) t) {G : Finset 𝔸} {y : Dst}
    (he : M.SegEnd D (Tree.cut (im t)) w G y w') :
    ∃ x, (L).SegEnd D (Tree.cut t) w G x w' ∧ segmentEnd hf x = y :=
  Proofs.segEnd_back hf ht he

end SSA.SignatureRestriction
