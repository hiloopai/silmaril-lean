module

public import Silmaril.SSA.RunEffectStarts.Pool.Thms

/-! A single free lock in **Neel Krishnaswami**'s SC pool model.
Silmaril's fitting-start criterion for *ssa-v2* §7.10 (L1) at
`9ec707a6a204412aa593cb94d6ebdd81dbcd44e3`. -/

@[expose] public section

namespace SSA.RunEffects.Starts

open Nom SepAlg Pool
open scoped ProdAlg

universe u
variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A X] {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ : A} {R : F} {w v y : W}

/-- A machine state with one whole, unheld lock and no other tokens. -/
def withLock (w : W) (ℓ : A) (R : F) : Part A W F :=
  (w, (cell W ℓ (LCell.full false R)).2)

theorem withLock_join (w : W) (ℓ : A) (R : F) :
    Join (w, emp) (cell W ℓ (LCell.full false R)) (withLock w ℓ R) :=
  ⟨join_emp w, join_comm (join_emp _)⟩

end SSA.RunEffects.Starts
