module

import Silmaril.SSA.KrishnaswamiInterpErasure.Compatibility.Model.Thms
import Silmaril.SSA.KrishnaswamiPoolContexts.RA.Atomic.StageExample.Thms

/-!
Use Neel Krishnaswami's interpretation-based erasure on the atomic stage.
See `docs/ssa/ssa-v2/krishnaswami-interp-erasure.md`.
-/

namespace SSA.Designated.RAV.Atomic

open _root_.SSA.Designated.Ref
open _root_.SSA.RAV.Atomic
open _root_.SSA.Std (SEOpD16)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

-- The staged allocation and CAS remain ordinary operations of the signature.
example : (casOnce (𝔸 := 𝔸)).erased =
    .op (.inl SEOpD16.alloc) (numA 0)
      (.op (.inr Op.allocAt) (numA 0)
        (.op (.inr Op.cas) casArg (.app .stoup (.var .z)))) := rfl

-- Compare the pools without assuming any SC model for this interpretation.
example : PErases (interp 𝔸 (Counting.IFam 𝔸)).IsGhost
    (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den PUnit.unit)))
    (St.init ((casOnce (𝔸 := 𝔸)).erased.tree (iThr 𝔸) PUnit.unit)) :=
  CTm.perases_erased (casOnce (𝔸 := 𝔸)) PUnit.unit

end SSA.Designated.RAV.Atomic

namespace SSA.Designated.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {p : S.CTy}

-- At a full model, both a region and a label can be passed to the old interpreter.
example (t : CTm T Γ ξ l p) : t.erased.tree T = t.er.den T := by
  rw [CTm.erased_eq_er, ETm.tree_eq_den]

end SSA.Designated.Ref
