module

public import Silmaril.SSA.RetainedNames.Reading
import Silmaril.Proofs.SSA.RetainedNames.Projection

/-! # Projection in the presence of a shared lock invariant -/

@[expose] public section

namespace Silmaril.SSA.RetainedNames

open _root_.SSA Nom SepAlg Machine

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W ι : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {El : ι → Type u} [∀ i, Nominal 𝔸 (El i)]

variable {M : Machine 𝔸 S W} {L : Context 𝔸 El W} {X : Type u} [Nominal 𝔸 X]
  {c c' : Tree (knownSig 𝔸 S El W).R X}
  {K D B : Finset 𝔸} {h s hs g w w' : W}
variable [DecidableEq ι] {F : Finset ι} {z : W × Free ι}

/-- A shared head cannot fault when the local reading is safe. A held lock may block. -/
theorem node_safe (hA : Acts (Allowed M L) c) (hn : ¬ (M.withKnown El).Faults c (h, Kn.some K))
    (hj : Join h g w) (a : (knownSig 𝔸 S El W).Act)
    (κ : (knownSig 𝔸 S El W).R a → Tree (knownSig 𝔸 S El W).R X)
    (hc : c = Tree.node a κ) : (shared M L).step a (w, Free.some F) ≠ none :=
  Proofs.node_safe hA hn hj a κ hc

/-- Replay one shared step locally, keeping the external frame fixed. A newly acquired
name may be bound locally even when the shared step binds nothing. The last two bounds
control future interactions with the other thread. -/
theorem project_step (hW : NomSepAlg.W1 𝔸 W)
    (hA : Acts (Allowed M L) c) (hn : ¬ (M.withKnown El).Faults c (h, Kn.some K))
    (hc : Supports (↑D : Set 𝔸) c) (hh : supp h ⊆ D) (hk : K ⊆ D)
    (hp : Disjoint (D \ K) (supp s))
    (inv : (s, Free.some F) ∈ LockInv (locks M L)) (hj : Join h s hs) (hw : Join hs g w)
    (st : (shared M L).Step c (w, Free.some F) B c' z) (hd : Disjoint B D) :
    ∃ h' s' hs' F' K' A, z.2 = Free.some F' ∧ (s', Free.some F') ∈ LockInv (locks M L) ∧
      Join h' s' hs' ∧ Join hs' g z.1 ∧
      (M.withKnown El).Step c (h, Kn.some K) A c' (h', Kn.some K') ∧
      K ⊆ K' ∧ K' ⊆ D ∪ supp s ∧ A ⊆ K' ∪ B ∧ supp s' ⊆ supp s ∪ K' :=
  Proofs.project_step hW hA hn hc hh hk hp inv hj hw st hd

end Silmaril.SSA.RetainedNames
