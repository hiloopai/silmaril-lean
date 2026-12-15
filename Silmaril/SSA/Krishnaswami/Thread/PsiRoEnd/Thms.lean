module

public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PsiRoEnd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiRoEnd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The ends of a read-only segment (notes/concurrent/model.md 5.12)

Every end of a `Ψ_ro` segment is at the part of the entry.

An end of a segment is reached by a run whose frame may be another state at each step.  The
actions of the machine keep the frame, so each step is a step from the part alone, and the run is
a run of the tree from the part alone, in one frame.  A tree with `Ψ_ro` agrees there with `⊥` or
with one `ret`, and so its exit in one frame is at the state of the entry.

* `SegEnd.exits_alone`: an end of a segment is an exit of a run from the part alone.
* `psiRo_end`: an end of a `Ψ_ro` segment is at the part of the entry.
* `psiRo_end_unique`: a `Ψ_ro` segment has one end.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Z : Type u} [Nominal 𝔸 Z]

/-- An end of a segment is an exit of a run of the tree from its part alone: each step, taken in
some frame, is a step from the part.  The tree does not fault from the part alone, and the actions
of the machine keep the frame.  Uses (W1). -/
theorem SegEnd.exits_alone (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {D D' : Finset 𝔸}
    {c : Tree S.R Z} {z : Z} {h h' : W} (hs : Supports (↑D : Set 𝔸) c) (hnf : ¬ M.Faults c h)
    (hx : M.SegEnd D c h D' z h') : ∃ B, M.Exits c h B z h' :=
  SegEnd.proof_exits_alone hW hP hs hnf hx

/-- An end of a `Ψ_ro` segment is at the part of the entry.  The actions of the machine keep the
frame.  Uses (W1). -/
theorem psiRo_end (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D D' : Finset 𝔸} {c : Tree S.R Z} {h h' : W} {z : Z}
    (hΨ : M.psiRo Z D c h) (hc : Supports (↑D : Set 𝔸) c)
    (hx : M.SegEnd D c h D' z h') : h' = h :=
  proof_psiRo_end hE hW hP hΨ hc hx

/-- A `Ψ_ro` segment has one end.  The actions of the machine keep the frame.  Uses (W1). -/
theorem psiRo_end_unique (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D D₁ D₂ : Finset 𝔸} {c : Tree S.R Z} {h h₁ h₂ : W} {z₁ z₂ : Z}
    (hΨ : M.psiRo Z D c h) (hc : Supports (↑D : Set 𝔸) c)
    (hx₁ : M.SegEnd D c h D₁ z₁ h₁) (hx₂ : M.SegEnd D c h D₂ z₂ h₂) : z₁ = z₂ ∧ h₁ = h₂ :=
  proof_psiRo_end_unique hE hW hP hΨ hc hx₁ hx₂

end Machine

end SSA
