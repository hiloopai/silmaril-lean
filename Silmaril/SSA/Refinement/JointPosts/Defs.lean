module

public import Silmaril.SSA.Refinement.LocalOutcomes.Defs

/-! Independent tests of Neel Krishnaswami's *ssa-v2*, decision 67 and
concurrent/refinement.md §§4.1, 4.12 at e62cbca4. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section
namespace SSA.Refinement.JointPosts

universe u
open Nom SepAlg

/-- A base action satisfying I0. It may fault, but cannot offer the empty
set of outcomes on a whole state. This condition is local to the code. -/
def BaseI0 {A W : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
    [NomSepAlg A W] [∀ k, Nominal A (S.Ret k)]
    (M : Machine A S W) (F : Type u) (a : (thrSigF A F S).Act) : Prop :=
  ∃ (k : S.Kind) (v : S.Arg k), a = ⟨.inl k, v⟩ ∧ ∀ w, M.step ⟨k, v⟩ w ≠ some ∅

end SSA.Refinement.JointPosts
