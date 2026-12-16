module

public import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.GhostMach.Thms
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.RelabelSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLocalFirst.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolUnif2.Thms
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.RA.Atomic.GhostMach

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostMach.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

/-! ## A machine with views, with the ghost step -/

section GhostMach

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ S₁ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Ret k)] [∀ k, Nominal 𝔸 (S₁.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]

/-! ### A ghost step, for any erasure -/

section AnyErase

/-- The outcomes of a ghost step at a view from `m`: `ν∅. ((b, V), m)` for each outcome
`ν∅. (b, erase m)` of the ghost step of the machine of threads.  For any erasure. -/
theorem mem_ghostOut_erase_iff (hW1 : NomSepAlg.W1 𝔸 W) (erase : Mem → W)
    (M₀ : Machine 𝔸 S₀ W) {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ} {m : Mem}
    {O : Set (Res 𝔸 (GKind.Ret 𝔸 El γ × W))} (V : RA.View 𝔸)
    (hO : (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (erase m) = some O)
    {o : Res 𝔸 ((GKind.Ret 𝔸 El γ × RA.View 𝔸) × Mem)} :
    o ∈ ghostOut V m O ↔ ∃ b, Res.mk ∅ (b, erase m) ∈ O ∧ o = Res.mk ∅ ((b, V), m) :=
  proof_mem_ghostOut_erase_iff hW1 erase M₀ V hO

/-- **A ghost step at a view**, on any machine with views with the ghost step from any erasure:
it makes no name, the view and the memory are as they were, and the result is that of a ghost
step of the machine of threads from the erased memory.  (W1) is asked of the states `W`. -/
theorem ghostMach_actStep_ghost (hW1 : NomSepAlg.W1 𝔸 W)
    (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) (erase : Mem → W) (M₀ : Machine 𝔸 S₀ W) {γ : GKind Srt}
    {𝓟 : GKind.Arg 𝔸 El W γ} {V V' : RA.View 𝔸} {m m' : Mem} {B : Finset 𝔸}
    {b : GKind.Ret 𝔸 El γ} :
    (ghostMach El MR erase M₀).ActStep
        (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₁ El W).withView 𝔸).Act) m B (b, V') m' ↔
      B = ∅ ∧ V' = V ∧ m' = m ∧
        ∃ O, (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (erase m) =
            some O ∧ Res.mk ∅ (b, erase m) ∈ O :=
  proof_ghostMach_actStep_ghost hW1 MR erase M₀

/-- **The ghost steps of a machine with views with the ghost step are ghost steps**
(`RStutters`): at a view, one that does not fault leaves the memory and the view as they were,
makes no name, and has an outcome.  For any machine with views and any erasure. -/
theorem ghostMach_rstutters (hW1 : NomSepAlg.W1 𝔸 W) (MR : Machine 𝔸 (S₁.withView 𝔸) Mem)
    (erase : Mem → W) (M₀ : Machine 𝔸 S₀ W) :
    RStutters (ghostMach El MR erase M₀) (IsGhostKind 𝔸 S₁ El W) :=
  proof_ghostMach_rstutters hW1 MR erase M₀

/-- **The machine with the ghost step is equivariant**, if the machine with views, the erasure
and the machine of the ghost steps are. -/
theorem ghostMach_equivariant [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₁.Arg k)]
    {MR : Machine 𝔸 (S₁.withView 𝔸) Mem} {erase : Mem → W} {M₀ : Machine 𝔸 S₀ W}
    (hMR : MR.Equivariant) (he : ∀ (π : FinPerm 𝔸) (m : Mem), erase (π • m) = π • erase m)
    (hM₀ : M₀.Equivariant) : (ghostMach El MR erase M₀).Equivariant :=
  proof_ghostMach_equivariant hMR he hM₀

end AnyErase

/-! ### With the erasure of an `Over` -/

section Over

variable [∀ k, Nominal 𝔸 (S₀.Arg k)] {M₀ : Machine 𝔸 S₀ W} (R : Over M₀ Mem)

/-- **A ghost step at a view**, on any machine with views with the ghost step from the erasure
of `R`: it makes no name, the view and the memory are as they were, and the result is that of a
ghost step of the machine of threads from the erased memory. -/
theorem Over.ghostMach_actStep_ghost_via_erase (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) {γ : GKind Srt}
    {𝓟 : GKind.Arg 𝔸 El W γ} {V V' : RA.View 𝔸} {m m' : Mem} {B : Finset 𝔸}
    {b : GKind.Ret 𝔸 El γ} :
    (ghostMach El MR R.erase M₀).ActStep
        (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₁ El W).withView 𝔸).Act) m B (b, V') m' ↔
      B = ∅ ∧ V' = V ∧ m' = m ∧
        ∃ O, (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m) =
            some O ∧ Res.mk ∅ (b, R.erase m) ∈ O :=
  RAV.ghostMach_actStep_ghost R.sc_w1 MR R.erase M₀

/-- **The ghost steps of a machine with views with the ghost step are ghost steps**: at a view,
one that does not fault leaves the memory and the view as they were, makes no name, and has an
outcome.  For any machine with views, with the ghost step from the erasure of `R`. -/
theorem Over.ghostMach_rstutters_via_erase (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) :
    RStutters (ghostMach El MR R.erase M₀) (IsGhostKind 𝔸 S₁ El W) :=
  RAV.ghostMach_rstutters R.sc_w1 MR R.erase M₀

end Over

end GhostMach

end RAV

end SSA
