module

public import Silmaril.SSA.RunEffectStarts.Lock.Defs
import Silmaril.Proofs.SSA.RunEffectStarts.Lock

/-! A single free lock in **Neel Krishnaswami**'s SC pool model.
Silmaril's fitting-start criterion for *ssa-v2* §7.10 (L1) at
`9ec707a6a204412aa593cb94d6ebdd81dbcd44e3`. -/

public section

namespace SSA.RunEffects.Starts

open Nom SepAlg Pool
open scoped ProdAlg

universe u
variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A X] {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ : A} {R : F} {w v y : W}

/-- Construct a fitting start with an empty observer and one free table
entry. Other witnesses of the invariant may have tokens. -/
theorem hasStart_withLock (prec : Precise sem R) (mem : (v, emp) ∈ sem R) (join : Join w v y) :
    HasStart S X sem D (withLock w ℓ R) :=
  Proofs.hasStart_withLock prec mem join

/-- For a state-only invariant, precision and compatibility are sufficient as well as necessary. -/
theorem hasStart_withLock_iff (state : ∀ r ∈ sem R, r.2 = emp) :
    HasStart S X sem D (withLock w ℓ R) ↔ Precise sem R ∧ ∃ v y, (v, emp) ∈ sem R ∧ Join w v y :=
  Proofs.hasStart_withLock_iff state

end SSA.RunEffects.Starts
