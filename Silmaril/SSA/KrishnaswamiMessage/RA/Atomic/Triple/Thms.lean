module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Triple.Thms
import Silmaril.Proofs.SSA.KrishnaswamiMessage.RA.Atomic.Triple

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Triple.lean
   Revision a2ebf544f396e3308a97fe978015623e04822480. See docs/ssa/ssa-v2/krishnaswami-message.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-- `(A ∗ B) ∗ C ⊢ (A ∗ C) ∗ B`. -/
theorem vstar_right_comm {A B C : VAssn 𝔸 Fam Fml} {V : RA.View 𝔸} :
    vstar (vstar A B) C V ⊆ vstar (vstar A C) B V :=
  proof_vstar_right_comm

/-- A product of two assertions that are precise at a view is precise at it. -/
theorem vstar_precise {A B : VAssn 𝔸 Fam Fml} {V : RA.View 𝔸} {z p p' : APart 𝔸 Fam Fml}
    (hA : ∀ a a', a ∈ A V → a' ∈ A V → Sub a z → Sub a' z → a = a')
    (hB : ∀ b b', b ∈ B V → b' ∈ B V → Sub b z → Sub b' z → b = b')
    (hp : p ∈ vstar A B V) (hp' : p' ∈ vstar A B V) (hs : Sub p z) (hs' : Sub p' z) : p = p' :=
  proof_vstar_precise hA hB hp hp' hs hs'

end Atomic

end RAV

end SSA
