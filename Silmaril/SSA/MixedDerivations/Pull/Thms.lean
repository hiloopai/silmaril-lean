module

public import Silmaril.SSA.MixedSafety.Relabel.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Pull

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.RAV SSA.Nom Silmaril.SSA.MixedSafety

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  {M L : Type} [NomSepAlg 𝔸 M] [Nominal 𝔸 L] (f : ActSig.Hom 𝔸 S T) {E : XFam 𝔸 T M L}

/-- Permutations commute with both directions of a signature map. -/
theorem pull_equiv (h : E.Equiv) : (pullFamily f E).Equiv :=
  Proofs.SSA.MixedDerivations.pull_equiv f h

theorem pull_names (h : E.Names) : (pullFamily f E).Names :=
  Proofs.SSA.MixedDerivations.pull_names f h

/-- Neither the forward argument map nor the backward reply map
introduces names. No injectivity is needed to forget names. -/
theorem pull_forget (h : E.Forget) : (pullFamily f E).Forget :=
  Proofs.SSA.MixedDerivations.pull_forget f h

theorem restrict_grows {N : Machine 𝔸 (T.withView 𝔸) M} (hb : f.RetBij)
    (hg : ViewGrows N) : ViewGrows (N.restrict f.withView) :=
  Proofs.SSA.MixedDerivations.restrict_grows f hb hg

end Silmaril.SSA.MixedDerivations
