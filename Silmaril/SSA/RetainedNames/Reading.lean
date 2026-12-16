module

public import Silmaril.SSA.RetainedNames.Defs
import Silmaril.Proofs.SSA.RetainedNames.Reading

/-! # Shared reading and local transfers for Neel Krishnaswami’s lock rule -/

@[expose] public section

namespace Silmaril.SSA.RetainedNames

open _root_.SSA Nom SepAlg Machine

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W ι : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {El : ι → Type u} [∀ i, Nominal 𝔸 (El i)]

variable (M : Machine 𝔸 S W) (L : Context 𝔸 El W)

/-- The lock table for the shared reading of a tree over `knownSig`. -/
noncomputable def locks : (untracked M L).Locks ι where
  op := op
  ok := ok L
  R := L.guard
  hacq := by exact Proofs.acq M L
  hrel := by exact Proofs.rel M L

/-- The pinned machine with the free-lock component. It has no known-name component. -/
noncomputable abbrev shared [DecidableEq ι] := lockMachine (locks M L)

variable {X : Type u} [Nominal 𝔸 X] {K D : Finset 𝔸} {h r h' : W}

/-- An incoming heap may mention live names already in K. Only genuinely new names bind. -/
theorem take_step (i : ι) (κ : El i → Tree (knownSig 𝔸 S El W).R X)
    (hs : Supports (↑D : Set 𝔸) (Tree.node (R := (knownSig 𝔸 S El W).R)
      ⟨.inr (.take i), L.family i⟩ κ))
    (hh : supp h ⊆ D) (hp : Disjoint (D \ (K ∪ supp (L.family i))) (supp r))
    (hr : r ∈ L.guard i) (hj : Join h r h') :
    (M.withKnown El).Step (Tree.node ⟨.inr (.take i), L.family i⟩ κ) (h, Kn.some K)
      (supp r \ (K ∪ supp (L.family i))) (κ (L.reply i)) (h', Kn.some (K ∪ supp r)) :=
  Proofs.take_step M L i κ hs hh hp hr hj

/-- Giving up a heap remembers all its names, including any previously private ones. -/
theorem give_step (i : ι) (κ : El i → Tree (knownSig 𝔸 S El W).R X)
    (hs : Supports (↑D : Set 𝔸) (Tree.node (R := (knownSig 𝔸 S El W).R)
      ⟨.inr (.give i), L.family i⟩ κ))
    (hr : r ∈ L.guard i) (hj : Join h' r h) :
    (M.withKnown El).Step (Tree.node ⟨.inr (.give i), L.family i⟩ κ) (h, Kn.some K)
      ∅ (κ (L.reply i)) (h', Kn.some (K ∪ supp r)) :=
  Proofs.give_step M L i κ hs hr hj

end Silmaril.SSA.RetainedNames
