module

public import Silmaril.SSA.KrishnaswamiRevised.Ref.Spawn.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Spawn.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

attribute [local instance] Machine.instNominalPUnit

theorem DerSRev.proof_sound {Sg : Specs I} {𝓔 : EffAlg I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {s : STm I Γ l} {P : Assn I Γ}
    (h : DerSRev Sg 𝓔 L s P) : ValidS L s P := by
  induction h with
  | lift d hr => exact ValidS.lift hW1 (DerRev.sound hE hI hW1 hW2 hSg hAx d) hr
  | spawn _ _ ih ih' => exact ValidS.spawn ih ih'
  | seq _ _ ih ih' => exact ValidS.seq ih ih'
  | par _ _ _ ih₁ ih₂ ih => exact ValidS.par ih₁ ih₂ ih
  | case _ _ ih ih' => exact ValidS.case ih ih'
  | iter _ ih => exact ValidS.iter ih
  | conseq _ hP ih => exact ih.conseq hP
  | narrow _ hL ih => exact ih.narrowRev hL.sound
  | frame _ F ih => exact ih.frame F
  | or _ _ ih ih' => exact ih.or ih'
  | bot => exact ValidS.bot

end Ref

end SSA
