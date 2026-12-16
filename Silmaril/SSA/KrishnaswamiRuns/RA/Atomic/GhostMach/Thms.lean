module

public import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.GhostMach.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRuns.RA.Atomic.GhostMach

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostMach.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

section GhostMach

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ S₁ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Ret k)] [∀ k, Nominal 𝔸 (S₁.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]

/-- A ghost step at a view faults exactly where the ghost step of the machine of threads faults
from the erasure. -/
theorem ghostMach_ghost_ne_none (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) (erase : Mem → W)
    (M₀ : Machine 𝔸 S₀ W) {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ} {V : RA.View 𝔸} {m : Mem} :
    (ghostMach El MR erase M₀).step
        (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₁ El W).withView 𝔸).Act) m ≠ none ↔
      (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (erase m) ≠ none :=
  proof_ghostMach_ghost_ne_none MR erase M₀

section Map

variable {S₂ : ActSig.{0}} [∀ k, Nominal 𝔸 (S₁.Arg k)] [∀ k, Nominal 𝔸 (S₂.Arg k)]
  [∀ k, Nominal 𝔸 (S₂.Ret k)]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem ghostMap_retBij {f : ActSig.Hom 𝔸 S₁ S₂} (hf : f.RetBij) :
    (ghostMap El W f).RetBij :=
  proof_ghostMap_retBij hf

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem ghostMap_inj {f : ActSig.Hom 𝔸 S₁ S₂} (hi : f.Inj) : (ghostMap El W f).Inj :=
  proof_ghostMap_inj hi

/-- **The restriction of the machine with the ghost step along `ghostMap El W f`** is the
restriction of the machine along `f`, with the ghost step. -/
theorem ghostMach_restrict (f : ActSig.Hom 𝔸 S₁ S₂) (MR : Machine 𝔸 (S₂.withView 𝔸) Mem)
    (erase : Mem → W) (M₀ : Machine 𝔸 S₀ W) :
    (ghostMach El MR erase M₀).restrict (ghostMap El W f).withView =
      ghostMach El (MR.restrict f.withView) erase M₀ :=
  proof_ghostMach_restrict f MR erase M₀

/-- **The machine with the ghost step, restricted to the actions of `S₁`, is the machine.** -/
theorem ghostMach_restrict_ghostIncl (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) (erase : Mem → W)
    (M₀ : Machine 𝔸 S₀ W) :
    (ghostMach El MR erase M₀).restrict (ghostIncl 𝔸 S₁ El W).withView = MR :=
  proof_ghostMach_restrict_ghostIncl MR erase M₀

end Map

/-! ### With the erasure of an `Over` -/

section Over

variable [∀ k, Nominal 𝔸 (S₀.Arg k)] {M₀ : Machine 𝔸 S₀ W} (R : Over M₀ Mem)

/-- The RA machine with the ghost step of `RA/Ghost.lean` is the machine with views of `R`, with
the ghost step from the erasure of `R`. -/
theorem Over.machT_eq_ghostMach : R.machT El = ghostMach El R.MR R.erase M₀ :=
  Over.proof_machT_eq_ghostMach R

/-- **A ghost step at a view**, on any machine with views with the ghost step from the erasure
of `R`: it makes no name, the view and the memory are as they were, and the result is that of a
ghost step of the machine of threads from the erased memory. -/
theorem Over.ghostMach_actStep_ghost (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) {γ : GKind Srt}
    {𝓟 : GKind.Arg 𝔸 El W γ} {V V' : RA.View 𝔸} {m m' : Mem} {B : Finset 𝔸}
    {b : GKind.Ret 𝔸 El γ} :
    (ghostMach El MR R.erase M₀).ActStep
        (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₁ El W).withView 𝔸).Act) m B (b, V') m' ↔
      B = ∅ ∧ V' = V ∧ m' = m ∧
        ∃ O, (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m) =
            some O ∧ Res.mk ∅ (b, R.erase m) ∈ O :=
  Over.proof_ghostMach_actStep_ghost R MR

/-- **The ghost steps of a machine with views with the ghost step are ghost steps**: at a view,
one that does not fault leaves the memory and the view as they were, makes no name, and has an
outcome.  For any machine with views, with the ghost step from the erasure of `R`. -/
theorem Over.ghostMach_rstutters (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) :
    RStutters (ghostMach El MR R.erase M₀) (IsGhostKind 𝔸 S₁ El W) :=
  Over.proof_ghostMach_rstutters R MR

end Over

end GhostMach

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem inclG_retBij : (inclG 𝔸).RetBij := ghostMap_retBij inclA_retBij

omit [Infinite 𝔸] in
theorem inclG_inj : (inclG 𝔸).Inj := ghostMap_inj inclA_inj

/-- **The machine of the stage with the ghost step, restricted to the actions of step 1 and the
ghost operations, is the RA machine of step 1 with the ghost step.** -/
theorem machG_restrict_inclG : (machG 𝔸).restrict (inclG 𝔸).withView = (overT 𝔸).MR :=
  proof_machG_restrict_inclG

/-- **The machine of the stage with the ghost step, restricted to the actions of the stage, is
the machine of the stage.** -/
theorem machG_restrict_ghostIncl :
    (machG 𝔸).restrict (ghostIncl 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)).withView =
      mach 𝔸 :=
  ghostMach_restrict_ghostIncl (mach 𝔸) (over 𝔸).erase (Std.machD16 𝔸)

/-- **The ghost steps of the machine of the stage with the ghost step are ghost steps.** -/
theorem machG_rstutters : RStutters (machG 𝔸) (IsGhost 𝔸) :=
  (over 𝔸).ghostMach_rstutters (mach 𝔸)

end Atomic

end RAV

end SSA
