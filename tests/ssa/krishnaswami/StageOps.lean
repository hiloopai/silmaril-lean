module

import Silmaril.SSA.KrishnaswamiStageOps.Thms

/-!
Clients of Neel Krishnaswami's mode-dependent read-only rule, safety theorem
and atomic exchange. See `docs/ssa/ssa-v2/krishnaswami-stage-ops.md`.
-/

namespace SSA.Lockset.Ref

open Nom SepAlg Designated.Ref
open scoped Pointwise ProdAlg
open SSA.Ref (CRuleD16)
open SSA.Specified.Ref (OpSpecs)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}
  {G : OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

-- Use a typed region from the preceding release with the new safety theorem.
example (A : Specified.Ref.Safety.Moded T G) (ro : ¬ R false .roInv)
    (er : ¬ R false .eqEffectReg) (el : ¬ R false .eqEffectLab)
    (h : Specified.Ref.CDerOn G 𝓔 Ax R (.reg .part L r P ε)) :
    (A.rel .part).ValidReg L r P :=
  CDerOn.reg_validIn A ro er el (CDerOn.ofSpecified ro h)

-- An existential over a separating conjunction can be used as the invariant.
example {B : S.Ty} (Q : FmlIn T (B :: Γ)) :
    CAssn.LocksetFree ((Q.assn.star (obsAny T (B :: Γ))).ex) :=
  ((CAssn.LocksetFree.assn Q).star CAssn.LocksetFree.obsAny).ex

example (γ : I.env Γ) (m : WithTop ℕ) : ¬ (Designated.Ref.obsA T Γ m ∅).LocksetFree :=
  CAssn.not_locksetFree_obsA γ m (O := ∅) (O' := {0}) (by simp)

end SSA.Lockset.Ref

namespace SSA.Designated.RAV.Atomic

open Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.RAV.Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} (T : Ref.ThrModel (interp 𝔸 Fam) 𝒩) (app : Fam → Val 𝔸 → T.Fml)

-- Both clauses use the same relation from StageRel.
example (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).Observe ∧ (aPart T app).OpXAt (xchgSpec T app happ) False :=
  ⟨aPart_observe, aPart_xchg happ⟩

end SSA.Designated.RAV.Atomic

#check SSA.Pool.EquivR.acquire_release
#check SSA.Pool.EquivR.join_join
#check SSA.Pool.EquivR.detach_past
#check SSA.Pool.EquivR.detach_fork
#check SSA.Pool.EquivR.fork_fork
#check SSA.Pool.EquivR.fork_join
