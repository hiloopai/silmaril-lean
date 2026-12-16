module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffRo.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSem I}
  {l k : S.LTy}
  {L : LTyR T.parts Γ l}

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

omit hW1 in
/-- **(ro) at a mode**: the safety clause of `ro-inv` as the rule of the mode `μ` asks it.  In the
partial mode the rule has the premise that `F'` is lockset-free, and the clause has it as a
hypothesis; in the total mode it is `SafeRel.RoInv`.  A relation that reads `ro` on the order of
runs, where there is no obligation token, has the clause with the hypothesis and not without
(`SC/Conc/RoRuns.lean`). -/
def SafeRel.RoInvAt (R : SafeRel T) (Es : EffSem I) (μ : Mode) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ}
    {r : CTm T Γ ξ l .reg} {δ : Fx}, R.ValidReg L r P → CEffReg Es L r P δ → δ.ro →
    (μ = .part → F'.LocksetFree) → ∀ φ : Fx,
    R.ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F)

omit hW1 in
/-- The clause with no premise gives the clause at each mode. -/
theorem SafeRel.RoInv.toAt {R : SafeRel T} (h : R.RoInv Es) (μ : Mode) : R.RoInvAt Es μ :=
  fun hs he hro _ φ => h hs he hro φ

end Ref

end SSA.Designated
