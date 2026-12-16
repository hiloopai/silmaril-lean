module

public import Silmaril.SSA.Refinement.RunValidity.Runs

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, decision 67.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

universe u

namespace SSA.Refinement.RunValidity.Bridge

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- Allow the observer to learn any finite set of fresh names in an
unmarked quiet move. States, parts and the pool are unchanged. -/
def extend (E : Pool.Env A W F X) : Pool.Env A W F X where
  Q := E.Q
  part := E.part
  move q B N l b q' := E.move q B N l b q' ∨ (N = B ∧ l = .quiet ∧ b = false ∧ q' = q)

instance (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] : MulAction (FinPerm A) (extend E).Q :=
  inferInstanceAs (MulAction (FinPerm A) E.Q)

end SSA.Refinement.RunValidity.Bridge
