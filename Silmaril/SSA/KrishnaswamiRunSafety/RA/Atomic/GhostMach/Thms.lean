module

public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostMach.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.RelabelSound.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolWeak.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunSafety.RA.Atomic.GhostMach

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostMach.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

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

/-- **A step of the machine with the ghost step does not lower the view**, if none of the
machine with views does: a ghost step keeps the view. -/
theorem ghostMach_viewGrows (hW1 : NomSepAlg.W1 𝔸 W) {MR : Machine 𝔸 (S₁.withView 𝔸) Mem}
    (hMR : ViewGrows MR) (erase : Mem → W) (M₀ : Machine 𝔸 S₀ W) :
    ViewGrows (ghostMach El MR erase M₀) :=
  proof_ghostMach_viewGrows hW1 hMR erase M₀

end AnyErase

end GhostMach

end RAV

end SSA
