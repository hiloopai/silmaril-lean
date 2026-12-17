module

public import Silmaril.SSA.SignatureRestriction.RA.Runs.Defs

import Silmaril.Proofs.SSA.SignatureRestriction.RA.Runs

/-! Renaming the private atoms of a target run removes the need for injectivity. -/

public section

namespace SSA.SignatureRestriction.Viewed

open Nom RAV

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} {hf : f.RetBij} {M : Machine 𝔸 (U.withView 𝔸) W}
  {σ : St 𝔸 S X} {τ : St 𝔸 U X} {w w' : W} {𝒱 : Views 𝔸} {B : Finset 𝔸}

/-- Agreement from arbitrary views and memory. Replies are bijective.
Action kinds and arguments may merge, and the pools need not be safe. -/
theorem scheduled (hE : M.Equivariant) (h : PRelab f hf σ τ) :
    Agrees (M.restrict f.withView) M σ τ :=
  Proofs.scheduled hE h

end SSA.SignatureRestriction.Viewed
