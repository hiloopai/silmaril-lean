module

public import Silmaril.SSA.OuterSoundness.Laws
public import Silmaril.SSA.DeterministicRule.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqEff.Thms
import Silmaril.Proofs.SSA.OuterSoundness.Transfer

/-! # T2 with inner effect transfer for Neel Krishnaswami's concurrent SSA -/

public section

namespace SSA.OuterSoundness

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {𝓔 : CEffAlg T} {Ax : CAx T} {Sg : Specs I}

theorem Proofs.mixed (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P)
    {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) :
    j.Sem ((EqSem.ofTEq T hE hI hW1 hLP).pick (EqSem.pool T hE hI hW1 hL))
      (EffSem.std hE hI hW1 hL) := by
  have hi : (EqSem.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false :=
    sat_ofPool_inner hE hI hW1 hL hW2 fun ha hv hv' =>
      DeterministicRule.pool_of_typed hE hI hW1 hL (hAx ha hv hv')
  refine CDer.sound hE hI hW1 hW2 hL hSg (EffGens.std hE hI hW1 hL hSg 𝓔)
    _ ?_ (keepsEff_ofTEq hE hI hW1 hL hLP) h
  intro b
  cases b
  · exact sat_ofTEq_inner hE hI hW1 hL hLP hW2 hAx
  · exact sat_outer hE hI hW1 hL hLP hi

theorem Proofs.sound (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P)
    {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) :
    j.Sem (fun _ => EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) := by
  have hm := Proofs.mixed hE hI hW1 hW2 hL hLP hSg hAx h
  cases j with
  | reg | lab => exact hm
  | eqReg b =>
    cases b
    · exact fun γ q hq D hg hd => Proofs.toPool hE hI hW1 hL hLP (hm γ q hq D hg hd)
    · exact hm
  | eqLab b =>
    cases b
    · exact fun γ e q hq D hg hd => Proofs.toPool hE hI hW1 hL hLP (hm γ e q hq D hg hd)
    · exact hm

end SSA.OuterSoundness
