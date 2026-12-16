module

public import Silmaril.SSA.KrishnaswamiErasure.RA.Atomic.StageRel.Defs
import Silmaril.Proofs.SSA.KrishnaswamiErasure.RA.Atomic.StageRel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageRel.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]

variable {𝒩 : sig.ThrDes} (T : Ref.ThrModel (interp 𝔸 Fam) 𝒩) (app : Fam → Val 𝔸 → T.Fml)

variable {T app}

/-! ## The clause of `observe` -/

/-- The tree of an `observe`, then `d`, is the node of the ghost kind with `d` after it. -/
theorem observe_bind {A : sig.Ty} (𝓟 : SSA.Fam 𝔸 ((interp 𝔸 Fam).ty A) (StW 𝔸 Fam)) {X : Type}
    (d : (interp 𝔸 Fam).ty A → T.Tr X) :
    Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) ((interp 𝔸 Fam).observe A 𝓟)) d =
      Tree.node (⟨.inl (.inr (.observe A)), 𝓟⟩ : (thrSigF 𝔸 T.Fml (gsigW 𝔸 Fam)).Act) d :=
  proof_observe_bind 𝓟 d

/-- **The clause of `observe`**: the `e` of the part of `P` is learnt.  The interpretation lets
an `observe` read a family that is kept when the cells are dropped, and the ghost step of the
machine reads the erased memory with no cell (`aSafeW_observe`). -/
theorem aPart_observe : (aPart T app).Observe :=
  proof_aPart_observe

end RAV.Atomic

end SSA.Designated
