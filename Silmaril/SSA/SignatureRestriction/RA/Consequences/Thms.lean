module

public import Silmaril.SSA.SignatureRestriction.RA.Runs.Thms
public import Silmaril.SSA.SignatureRestriction.Institution.Thms

import Silmaril.Proofs.SSA.SignatureRestriction.RA.Consequences

/-! Composition, the ordinary RA output, and arbitrary framed triples. -/

public section

namespace SSA.SignatureRestriction.Viewed

open Nom RAV

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {S U T : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  {L : Machine 𝔸 (S.withView 𝔸) W} {M : Machine 𝔸 (U.withView 𝔸) W}
  {N : Machine 𝔸 (T.withView 𝔸) W} {σ : St 𝔸 S X} {τ : St 𝔸 U X} {υ : St 𝔸 T X}

theorem restrict_id (L : Machine 𝔸 (S.withView 𝔸) W) :
    L.restrict (identity 𝔸 S).withView = L :=
  Proofs.restrict_id L

theorem restrict_comp (f : ActSig.Hom 𝔸 S U) (g : ActSig.Hom 𝔸 U T)
    (N : Machine 𝔸 (T.withView 𝔸) W) :
    N.restrict (compose f g).withView = (N.restrict g.withView).restrict f.withView :=
  Proofs.restrict_comp f g N

theorem Agrees.trans (a : Agrees L M σ τ) (b : Agrees M N τ υ) : Agrees L N σ υ :=
  Proofs.Agrees.trans a b

/-- The original fault-masking RA observations, without the final view. -/
theorem Agrees.out (a : Agrees L M σ τ) (v : Views 𝔸) (w : W) :
    outR L (σ, v) w = outR M (τ, v) w :=
  Proofs.Agrees.out a v w

variable (P : Set (RA.View 𝔸 × W)) (Q : Set (X × RA.View 𝔸 × W))

/-- The postcondition need not be equivariant. Reuse the same fresh representative and frame. -/
theorem Agrees.triple (a : Agrees L M σ τ) : RPoolTripleV L σ P Q ↔ RPoolTripleV M τ P Q :=
  Proofs.Agrees.triple P Q a

theorem Agrees.total (a : Agrees L M σ τ) :
    RPoolTripleTotalV L σ P Q ↔ RPoolTripleTotalV M τ P Q :=
  Proofs.Agrees.total P Q a

end SSA.SignatureRestriction.Viewed
