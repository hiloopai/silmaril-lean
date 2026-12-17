module

public import Silmaril.SSA.SignatureRestriction.Segment.Defs
public import Silmaril.SSA.SignatureRestriction.Safety.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.Segment

/-!
# Equality at a type under a change of signature

Neel Krishnaswami's equality tests both first segments beside every named
environment, then the continuations of matched thread nodes. The proofs
here allow the signature map to identify model actions.
-/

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
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

variable {D : Finset 𝔸} {w : W}

variable {t t' : Tree (thrSigF 𝔸 F S).R X}
  {ρ : Finset 𝔸 → Tree.End 𝔸 F S X → Tree.End 𝔸 F S X → W → Prop}
  {τ : Finset 𝔸 → Tree.End 𝔸 F U X → Tree.End 𝔸 F U X → W → Prop}

/-- Map agreement beside all named environments. The target end relation
need only contain images of related source ends. -/
theorem segment (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hw : supp w ⊆ D) (ht : Supports (↑D : Set 𝔸) t) (ht' : Supports (↑D : Set 𝔸) t')
    (he : ∀ G x x' w', ρ G x x' w' → τ G (segmentEnd hf x) (segmentEnd hf x') w')
    (h : (M.restrict f).RelNom ρ D (Tree.cut t) (Tree.cut t') w) :
    M.RelNom τ D (Tree.cut (Tree.relabel f hf t)) (Tree.cut (Tree.relabel f hf t')) w :=
  Proofs.segment hf hI hW hw ht ht' he h

/-- Pull agreement back along both supported roots. The end test only
concerns ends supported by the joint set of known names. -/
theorem segment_back (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hw : supp w ⊆ D) (ht : Supports (↑D : Set 𝔸) t) (ht' : Supports (↑D : Set 𝔸) t')
    (he : ∀ (G : Finset 𝔸) x x' w', Supports (↑G : Set 𝔸) x → Supports (↑G : Set 𝔸) x' →
      τ G (segmentEnd hf x) (segmentEnd hf x') w' → ρ G x x' w')
    (h : M.RelNom τ D (Tree.cut (Tree.relabel f hf t)) (Tree.cut (Tree.relabel f hf t')) w) :
    (M.restrict f).RelNom ρ D (Tree.cut t) (Tree.cut t') w :=
  Proofs.segment_back hf hI hW hw ht ht' he h

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W F)} {Sp : Finset 𝔸 → Set (Part 𝔸 W F)}
  {a b : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F}

/-- Equality at a type is preserved, including the continuations of all thread operations. -/
theorem teq (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (h : (M.restrict f).TEqRev sem Q Sp D a b p) :
    M.TEqRev sem Q Sp D (Tree.relabel f hf a) (Tree.relabel f hf b) p :=
  Proofs.teq hf hI hW h

/-- Reflection needs support of the two original roots, even if opcode merging hides names. -/
theorem teq_back (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (ha : Supports (↑D : Set 𝔸) a) (hb : Supports (↑D : Set 𝔸) b)
    (h : M.TEqRev sem Q Sp D (Tree.relabel f hf a) (Tree.relabel f hf b) p) :
    (M.restrict f).TEqRev sem Q Sp D a b p :=
  Proofs.teq_back hf hI hW ha hb h

theorem teq_iff (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) :
    (M.restrict f).TEqRev sem Q Sp D a b p ↔ Supports (↑D : Set 𝔸) a ∧
      Supports (↑D : Set 𝔸) b ∧ M.TEqRev sem Q Sp D (Tree.relabel f hf a) (Tree.relabel f hf b) p :=
  Proofs.teq_iff hf hI hW

end SSA.SignatureRestriction
