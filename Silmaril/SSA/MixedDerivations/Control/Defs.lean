module

public import Silmaril.SSA.MixedDerivations.Parts.Defs

/-! The return and knowledge tests of partial safety, independent of the
presentation of the typed calculus. The set of obligations can change
without changing the level of the token. -/

@[expose] public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F L X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 L]

abbrev Post (𝔸 F L X : Type) := X → Set (LPart 𝔸 (State 𝔸 F) L)

def resultSet (A : Post 𝔸 F L X) (o : Obs) : Set (X × RA.View 𝔸 × Atomic.APart 𝔸 F L) :=
  {y | (∃ O, (project y.2.2, o.set O) ∈ A y.1) ∧ Current y.2.1 y.2.2.1}

theorem result_set (A : Post 𝔸 F L X) (o : Obs) (O : Finset ℕ) :
    resultSet A (o.set O) = resultSet A o := by simp only [resultSet, Obs.set_set]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  (N : Machine 𝔸 (S.withView 𝔸) (Atomic.CMem 𝔸 F)) (sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L)
  (E : XFam 𝔸 S (Atomic.CMem 𝔸 F) L) [Nominal 𝔸 X]

/-- The tree judgement in `MixedSafety.partRel`, also for signatures
that have no model without views. -/
abbrev Held (A : Post 𝔸 F L X) (D : Finset 𝔸) (V : RA.View 𝔸)
    (c : SSA.Tree (thrSigF 𝔸 L S).R X) (p : Atomic.APart 𝔸 F L) (o : Obs) : Prop :=
  RSafeX N sem E (fun _ => resultSet A o) (fun _ => ∅) D V c p

end Silmaril.SSA.MixedDerivations
