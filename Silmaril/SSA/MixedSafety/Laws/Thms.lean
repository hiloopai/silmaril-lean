module

public import Silmaril.SSA.MixedSafety.Machine.Thms
import Silmaril.Proofs.SSA.MixedSafety.Laws

public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg SSA.RAV
open scoped Pointwise ProdAlg

variable {𝔸 M W I : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {S A : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (A.Ret k)]
  [NomSepAlg 𝔸 M] [NomSepAlg 𝔸 W] (El : I → Type) [∀ i, Nominal 𝔸 (El i)]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem reply_smul (π : FinPerm 𝔸) (g : GKind I) (a : GKind.Arg 𝔸 El W g) (w : W) :
    reply El g (π • a) (π • w) = (reply El g a w).map (π • ·) :=
  Proofs.SSA.MixedSafety.reply_smul El π g a w

variable [∀ k, Nominal 𝔸 (S.Arg k)] {N : Machine 𝔸 (S.withView 𝔸) M}
  {see : M → W} (M₀ : Machine 𝔸 A W)

/-- No equivariance assumption on the auxiliary machine. Only the
observation of the projected state depends on the ghost argument. -/
theorem equivariant (hW : NomSepAlg.W1 𝔸 W) (hn : N.Equivariant)
    (he : ∀ (π : FinPerm 𝔸) m, see (π • m) = π • see m) :
    (ghostMach El N see M₀).Equivariant :=
  Proofs.SSA.MixedSafety.equivariant El M₀ hW hn he

/-- A successful ghost outcome is unique. Equivariance therefore
bounds its support by the argument, the incoming view and the memory. -/
theorem noInvent (hW : NomSepAlg.W1 𝔸 W) (hn : N.NoInvent)
    (he : ∀ (π : FinPerm 𝔸) m, see (π • m) = π • see m) :
    (ghostMach El N see M₀).NoInvent :=
  Proofs.SSA.MixedSafety.noInvent El M₀ hW hn he

end Silmaril.SSA.MixedSafety
