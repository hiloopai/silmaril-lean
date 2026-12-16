module

public import Silmaril.SSA.Krishnaswami.Par.Take.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.Take.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Take.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {ι : Type u}

/-- The locks of `take` have no names, if their families have none. -/
theorem takeLocks_closed (hW1 : NomSepAlg.W1 𝔸 W) {s : ι → Srt}
    (𝓟 : ∀ i, Fam 𝔸 (El (s i)) W) (e : ∀ i, El (s i)) (hdet : ∀ i, (𝓟 i).Determinate)
    (hone : ∀ i a p, p ∈ (𝓟 i).sat a → a = e i)
    (hinj : Function.Injective fun i => (⟨s i, 𝓟 i⟩ : Σ s, Fam 𝔸 (El s) W))
    (hfix : ∀ (π : FinPerm 𝔸) i, π • 𝓟 i = 𝓟 i) (hfe : ∀ (π : FinPerm 𝔸) i, π • e i = e i) :
    (takeLocks M₀ hW1 𝓟 e hdet hone hinj).Closed :=
  proof_takeLocks_closed hW1 𝓟 e hdet hone hinj hfix hfe

variable [DecidableEq ι]

/-- par 8.7: the rule of `par` with locks whose `acquire` is `take`, as a triple of `c₁ ∥ c₂` in
the machine with the locks.  The threads are trees of typed terms that may take; their triples
are in the machine with `take`.  There is no hypothesis on the names of the heaps that the
locks guard, and none (I8). -/
theorem take_inter_triple (hE₀ : M₀.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {s : ι → Srt}
    (𝓟 : ∀ i, Fam 𝔸 (El (s i)) W) (e : ∀ i, El (s i)) (hdet : ∀ i, (𝓟 i).Determinate)
    (hone : ∀ i a p, p ∈ (𝓟 i).sat a → a = e i)
    (hinj : Function.Injective fun i => (⟨s i, 𝓟 i⟩ : Σ s, Fam 𝔸 (El s) W))
    (hfix : ∀ (π : FinPerm 𝔸) i, π • 𝓟 i = 𝓟 i) (hfe : ∀ (π : FinPerm 𝔸) i, π • e i = e i)
    (𝒮 : (lockMachine (takeLocks M₀ hW1 𝓟 e hdet hone hinj)).Sched)
    {c₁ : Tree (takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W).R X}
    {c₂ : Tree (takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W).R Y}
    (hA₁ : Acts (TAct El M₀) c₁) (hA₂ : Acts (TAct El M₀) c₂)
    {s₁ s₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : ((M₀.withGhost El).withTake El).Triple c₁ P₁ Q₁)
    (hT₂ : ((M₀.withGhost El).withTake El).Triple c₂ P₂ Q₂)
    {sQ₁ sQ₂ : Finset 𝔸} (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) :
    (lockMachine (takeLocks M₀ hW1 𝓟 e hdet hone hinj)).Triple (𝒮.inter c₁ c₂)
      (star (up ι (star P₁ P₂)) (LockInv (takeLocks M₀ hW1 𝓟 e hdet hone hinj)))
      (starPost (upPost ι (parPost 𝔸 Q₁ Q₂)) (LockInv (takeLocks M₀ hW1 𝓟 e hdet hone hinj))) :=
  Locks.inter_triple_acts _ (takeLocks_closed hW1 𝓟 e hdet hone hinj hfix hfe)
    (withTake_equivariant (withGhost_equivariant hE₀)) 𝒮 hW1
    (fun _ h => TAct.persAct hW1 h) hA₁ hA₂ hT₁ hT₂ hQ₁ hQ₂ hs₁ hs₂

end Ghost

end Machine

end SSA
