module

public import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.GhostMach.Thms
public import Silmaril.SSA.MixedSafety.Typed.Thms
public import Silmaril.SSA.MixedSafety.Relabel.Thms
import Silmaril.Proofs.SSA.MixedSafety.Machine

public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg SSA.RAV
open scoped ProdAlg Pointwise

variable {𝔸 M W I : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {S A : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (A.Ret k)]
  [NomSepAlg 𝔸 M] [NomSepAlg 𝔸 W] (El : I → Type) [∀ i, Nominal 𝔸 (El i)]
  (N : Machine 𝔸 (S.withView 𝔸) M) (see : M → W) (M₀ : Machine 𝔸 A W)

/-- Exact ghost step for any projection to the observed state. The
auxiliary machine contributes no transitions at these kinds. -/
theorem ghost_reply (hW : NomSepAlg.W1 𝔸 W) (g : GKind I)
    (a : GKind.Arg 𝔸 El W g) (V : RA.View 𝔸) (m : M) :
    (ghostMach El N see M₀).step ⟨.inr g, (a, V)⟩ m =
      (reply El g a (see m)).map (fun b => {Res.mk ∅ ((b, V), m)}) :=
  Proofs.SSA.MixedSafety.ghost_reply El N see M₀ hW g a V m

/-- All representatives of a successful ghost step. -/
theorem ghost_step (hW : NomSepAlg.W1 𝔸 W) {g : GKind I}
    {a : GKind.Arg 𝔸 El W g} {V V' : RA.View 𝔸} {m m' : M}
    {B : Finset 𝔸} {b : GKind.Ret 𝔸 El g} :
    (ghostMach El N see M₀).ActStep ⟨.inr g, (a, V)⟩ m B (b, V') m' ↔
      B = ∅ ∧ V' = V ∧ m' = m ∧ reply El g a (see m) = some b :=
  Proofs.SSA.MixedSafety.ghost_step El N see M₀ hW

theorem stutters (hW : NomSepAlg.W1 𝔸 W) :
    RStutters (ghostMach El N see M₀) (IsGhostKind 𝔸 S El W) :=
  Proofs.SSA.MixedSafety.stutters El N see M₀ hW

theorem viewGrows (hW : NomSepAlg.W1 𝔸 W) (hn : ViewGrows N) :
    ViewGrows (ghostMach El N see M₀) :=
  Proofs.SSA.MixedSafety.viewGrows El N see M₀ hW hn

variable [∀ k, Nominal 𝔸 (S.Arg k)] {F X : Type} [Nominal 𝔸 F] [Nominal 𝔸 X]
  {sem : RSem 𝔸 M F} {E : XFam 𝔸 S M F} {Q : RPostQ 𝔸 M F X}
  {Z : RPostS 𝔸 M F} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : SSA.Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 M F}

/-- The atomic clauses give exactly the old safety judgement on embedded
trees. No law of the projection or the auxiliary machine is needed. -/
theorem embedded_iff :
    RSafeX (ghostMach El N see M₀) sem (ghostFamily El W E) Q Z D V
      (Tree.relabel (ghostIncl 𝔸 S El W) ghostIncl_retBij c) p ↔
    RSafeX N sem E Q Z D V c p := by
  rw [relabel_iff ghostIncl_retBij ghostIncl_inj, ghostMach_restrict_ghostIncl, pull_ghostFamily]

end Silmaril.SSA.MixedSafety
