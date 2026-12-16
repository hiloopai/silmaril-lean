module

public import Silmaril.SSA.Krishnaswami.Par.Take.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Take.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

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

theorem proof_takeLocks_closed (hW1 : NomSepAlg.W1 𝔸 W) {s : ι → Srt}
    (𝓟 : ∀ i, Fam 𝔸 (El (s i)) W) (e : ∀ i, El (s i)) (hdet : ∀ i, (𝓟 i).Determinate)
    (hone : ∀ i a p, p ∈ (𝓟 i).sat a → a = e i)
    (hinj : Function.Injective fun i => (⟨s i, 𝓟 i⟩ : Σ s, Fam 𝔸 (El s) W))
    (hfix : ∀ (π : FinPerm 𝔸) i, π • 𝓟 i = 𝓟 i) (hfe : ∀ (π : FinPerm 𝔸) i, π • e i = e i) :
    (takeLocks M₀ hW1 𝓟 e hdet hone hinj).Closed :=
  Locks.ofFamily_closed
    (fun π i => by
      show ActSig.Act.mk (S := takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W) (.inr (s i)) (π • 𝓟 i) = _
      rw [hfix])
    (fun π i => by
      show ActSig.Act.mk (S := takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W)
        (.inl (.inr (.exhale (s i)))) (π • 𝓟 i) = _
      rw [hfix])
    (fun π i b hb => by
      have hb' : (b : El (s i)) = e i := hb
      show π • (b : El (s i)) = e i
      rw [hb']
      exact hfe π i)
    (fun π i b hb => by
      have hb' : (b : El (s i)) = e i := hb
      show π • (b : El (s i)) = e i
      rw [hb']
      exact hfe π i)
    (fun π i _ hr => Fam.smul_mem_sat (hfix π i) (hfe π i) hr)

end Ghost

end Machine

end SSA
