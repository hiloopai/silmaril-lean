module

public import Silmaril.SSA.RetainedNames.Thms
public import Silmaril.SSA.Krishnaswami.Par.Merge.Thms

/-! # A critical section that acquires and immediately releases one lock -/

@[expose] public section

namespace Silmaril.SSA.RetainedNames

open _root_.SSA Nom SepAlg Machine

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W ι : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {El : ι → Type u} [∀ i, Nominal 𝔸 (El i)]

/-- `take; give` with no intervening action. -/
noncomputable def roundTrip (S : ActSig.{u}) (L : Context 𝔸 El W) (i : ι) :
    Tree (knownSig 𝔸 S El W).R (El i) :=
  Tree.node ⟨.inr (.take i), L.family i⟩ fun _ =>
    Tree.op (R := (knownSig 𝔸 S El W).R) ⟨.inr (.give i), L.family i⟩

/-- The postcondition of release, leaving a heap satisfying the original assertion. -/
def restored (L : Context 𝔸 El W) (i : ι) (P : Set W) : Set (El i × W) :=
  {q | q.2 ∈ P ∧ q.1 = L.reply i}

/-- Compatibility of owned and framed parts, as used by the §7.5 coverage lemma. -/
def room {V : Type*} [SepAlg V] (h g : V) : Prop := ∃ z, Join h g z

end Silmaril.SSA.RetainedNames
