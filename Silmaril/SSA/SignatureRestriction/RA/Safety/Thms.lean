module

public import Silmaril.SSA.SignatureRestriction.RA.Safety.Defs

import Silmaril.Proofs.SSA.SignatureRestriction.RA.Safety

/-! Reflection for the RA clauses of Neel Krishnaswami's thread safety. -/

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

variable {Q : RPostQ 𝔸 W F X} {Sp : RPostS 𝔸 W F}
  {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F}

/-- Exact criterion at a fixed view and part. No overlay is required. -/
theorem safe_iff : RSafeD (M.restrict f.withView) sem Q Sp D V c p ↔
    Supports (↑D : Set 𝔸) c ∧ RSafeD M sem Q Sp D V (Tree.relabel f hf c) p :=
  Proofs.safe_iff hf

/-- For extra clauses, only test opcodes in the image. -/
theorem safeX_iff {E : XFam 𝔸 U W F}
    (he : ∀ k C, E (f.kind k) = some C → RecordsReply C) :
    RSafeX (M.restrict f.withView) sem (XFam.comap f E) Q Sp D V c p ↔
      Supports (↑D : Set 𝔸) c ∧ RSafeX M sem E Q Sp D V (Tree.relabel f hf c) p :=
  Proofs.safeX_iff hf he

end SSA.SignatureRestriction.Viewed
