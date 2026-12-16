module

public import Silmaril.SSA.MixedSafety.Machine.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldStep.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety
open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg SSA.RAV
open scoped ProdAlg

variable {𝔸 M L W I : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S A : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (A.Ret k)]
  [NomSepAlg 𝔸 M] [NomSepAlg 𝔸 L] [NomSepAlg 𝔸 W] (El : I → Type) [∀ i, Nominal 𝔸 (El i)]
  {N : Machine 𝔸 (S.withView 𝔸) M} {K : Machine 𝔸 (S.withView 𝔸) L}
  (see : M → W) (M₀ : Machine 𝔸 A W) (hW : NomSepAlg.W1 𝔸 W)

@[expose] def beside (B : Beside N K) :
    Beside (ghostMach El N see M₀) (ghostMach El K (see ∘ B.mem) M₀) where
  mem := B.mem
  fault := by
    rintro ⟨k | g, a, V⟩ z hn
    · exact B.fault (a := ⟨k, (a, V)⟩) hn
    · exact (ghostMach_ghost_ne_none N see M₀).mpr
        ((ghostMach_ghost_ne_none K (see ∘ B.mem) M₀).mp hn)
  step := by
    rintro ⟨k | g, a, V⟩ z H ⟨b, V'⟩ m' hs hd
    · exact B.step (a := ⟨k, (a, V)⟩) hs hd
    · obtain ⟨rfl, rfl, rfl, hb⟩ := (ghost_step El N see M₀ hW).mp hs
      exact ⟨z, (ghost_step El K (see ∘ B.mem) M₀ hW).mpr ⟨rfl, rfl, rfl, hb⟩, rfl⟩

variable {F : Type} [Nominal 𝔸 F] {B : Beside N K} {E : XFam 𝔸 S L F}

@[expose] def world (U : WExt B E) :
    WExt (beside El see M₀ hW B) (ghostFamily El W E) where
  Inv := U.Inv
  base := by
    rintro (k | g) a V x z z' H ⟨b, V'⟩ hc hi hs
    · exact U.base (Option.map_eq_none_iff.mp hc) hi hs
    · rw [((ghost_step El K (see ∘ B.mem) M₀ hW).mp hs).2.2.1]
      exact hi
  extra := by
    rintro (k | g) C hc
    · obtain ⟨C₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact U.extra h₀
    · cases hc

end Silmaril.Proofs.SSA.MixedSafety
