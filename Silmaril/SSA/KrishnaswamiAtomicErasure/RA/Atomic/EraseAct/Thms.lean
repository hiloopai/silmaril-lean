module

public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.EraseAct.Defs
import Silmaril.Proofs.SSA.KrishnaswamiAtomicErasure.RA.Atomic.EraseAct

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/EraseAct.lean
   Revision 689b6d0ecb6b53ec173fd19382d91d3a749f3f63. See docs/ssa/ssa-v2/krishnaswami-atomic-erasure.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Designated.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩}

/-- **The tree of an erased term over the actions alone, read with the ghost kinds, is the tree
of the erased term.**  So the tree of an erased term has no ghost node. -/
theorem _root_.SSA.Designated.ETm.relabel_den₀ : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm 𝒩 Γ l P) → (γ : I.env Γ) → ESemIncl I l P (t.den₀ T γ) (t.tree T γ) :=
  @_root_.SSA.Designated.ETm.proof_relabel_den₀ 𝔸 _ _ S 𝒟 𝒩 W _ I T

/-- The same for a region, as an equation of trees. -/
theorem _root_.SSA.Designated.ETm.relabel_den₀_reg {Γ : Ctx S} {l : S.LTy} (r : ETm 𝒩 Γ l .reg)
    (γ : I.env Γ) :
    Tree.relabel₀ I.inclG RAV.ghostIncl_retBij (r.den₀ T γ) = r.tree T γ :=
  ETm.relabel_den₀ r γ

/-- The names of the environment support the tree of an erased region over the actions alone. -/
theorem _root_.SSA.Designated.ETm.supports_den₀ {Γ : Ctx S} {l : S.LTy} (r : ETm 𝒩 Γ l .reg)
    (γ : I.env Γ) : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (r.den₀ T γ) :=
  (Tree.supports_relabel₀_iff (f := I.inclG) (hf := RAV.ghostIncl_retBij) RAV.ghostIncl_inj).1
    ((ETm.relabel_den₀_reg r γ).symm ▸ ETm.supports_tree r γ)

/-- **The pool of the tree of an erased region is the pool of its tree over the actions alone,
read with the ghost kinds.** -/
theorem _root_.SSA.Designated.ETm.prelab_den₀ {Γ : Ctx S} {l : S.LTy} (r : ETm 𝒩 Γ l .reg)
    (γ : I.env Γ) :
    RAV.PRelab I.inclG RAV.ghostIncl_retBij (St.init (r.den₀ T γ)) (St.init (r.tree T γ)) :=
  ETm.relabel_den₀_reg r γ ▸ RAV.PRelab.init ⟨supp γ, ETm.supports_den₀ r γ⟩

end Designated.Ref

end SSA
