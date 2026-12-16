module

public import Silmaril.SSA.MixedSafety.Relabel.Defs
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Relabel.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms
import Silmaril.Proofs.SSA.MixedSafety.Relabel

public section
namespace Silmaril.SSA.MixedSafety

open _root_.SSA SSA.RAV SSA.Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  {M F : Type} [NomSepAlg 𝔸 M] [Nominal 𝔸 F]
  {X : Type} [Nominal 𝔸 X] {f : ActSig.Hom 𝔸 S T} {E : XFam 𝔸 T M F}
  {N : Machine 𝔸 (T.withView 𝔸) M} {sem : RSem 𝔸 M F}
  {Q : RPostQ 𝔸 M F X} {Z : RPostS 𝔸 M F} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : Part 𝔸 M F} {c : Tree (thrSigF 𝔸 F S).R X}

/-- Preserve greatest-fixed-point RA safety on all thread trees. Only replies
must be bijective. Extra clauses are pulled back, as are machine steps. -/
theorem relabel_safe (hf : f.RetBij)
    (hs : RSafeX (N.restrict f.withView) sem (pullFamily f E) Q Z D V c p) :
    RSafeX N sem E Q Z D V (Tree.relabel f hf c) p :=
  Proofs.SSA.MixedSafety.relabel_safe hf hs

/-- Injectivity also reflects safety, including the finite support test. -/
theorem relabel_iff (hf : f.RetBij) (hi : f.Inj) :
    RSafeX N sem E Q Z D V (Tree.relabel f hf c) p ↔
      RSafeX (N.restrict f.withView) sem (pullFamily f E) Q Z D V c p :=
  ⟨Proofs.SSA.MixedSafety.safe_of_relabel hf hi, relabel_safe hf⟩

end Silmaril.SSA.MixedSafety
