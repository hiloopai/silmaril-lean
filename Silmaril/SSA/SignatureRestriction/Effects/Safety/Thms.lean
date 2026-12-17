module

public import Silmaril.SSA.SignatureRestriction.Effects.Segment.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Gen.Thms

import Silmaril.Proofs.SSA.SignatureRestriction.Effects.Safety

/-! Transport the effect clause of Neel Krishnaswami. -/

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
  {M : Machine 𝔸 U W} {D : Finset 𝔸}
variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W F)} {Sp : Finset 𝔸 → Set (Part 𝔸 W F)}
  {sem : F → Set (Part 𝔸 W F)} {p : Part 𝔸 W F} {c : Tree (thrSigF 𝔸 F S).R X}

local notation "Src" => Tree.End 𝔸 F S X
local notation "Dst" => Tree.End 𝔸 F U X
local notation "im" => Tree.relabel f hf
local notation "L" => M.restrict f

/-- Any comparison of segment predicates on supported cuts extends to
the coinductive effect clause, with the same stop and exit postconditions. -/
theorem piSafe {Ψ : (L).SegPred} {Φ : M.SegPred} {π : Pred}
    (seg : ∀ {D : Finset 𝔸} {t : Tree (thrSigF 𝔸 F S).R X} {w}, Supports (↑D : Set 𝔸) t →
      Ψ Src D (Tree.cut t) w → Φ Dst D (Tree.cut (im t)) w)
    (hs : (L).PiSafeRev sem Ψ (thrGen π) Q Sp D c p) :
    M.PiSafeRev sem Φ (thrGen π) Q Sp D (im c) p :=
  Proofs.piSafe hf seg hs

end SSA.SignatureRestriction
