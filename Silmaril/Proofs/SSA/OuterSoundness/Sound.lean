module

public import Silmaril.SSA.OuterSoundness.Laws
public import Silmaril.SSA.DeterministicRule.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqEff.Thms
import Silmaril.Proofs.SSA.OuterSoundness.Step

/-! # T2 with inner effect transfer for Neel Krishnaswami's concurrent SSA -/

public section

namespace SSA.OuterSoundness

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {𝓔 : CEffAlg T} {Ax : CAx T} {Sg : Specs I}

theorem Proofs.sound (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P)
    {j : CJudg T 𝓔} (h : Der Sg 𝓔 Ax j) :
    j.Sem (fun _ => EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) := by
  have hi : (EqSem.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false :=
    sat_ofPool_inner hE hI hW1 hL hW2 fun ha hv hv' =>
      DeterministicRule.pool_of_typed hE hI hW1 hL (hAx ha hv hv')
  have valid {i} (d : Der Sg 𝓔 Ax i) : i.Valid (EffSem.std hE hI hW1 hL) :=
    CDer.valid hE hI hW1 hW2 hL hSg (EffGens.std hE hI hW1 hL hSg 𝓔)
      (EqSem.ofTEq T hE hI hW1 hLP) (sat_ofTEq_inner hE hI hW1 hL hLP hW2 hAx)
      (keepsEff_ofTEq hE hI hW1 hL hLP) d.toCDer
  induction h with
  | inner inner d =>
    exact DeterministicRule.Der.sound_pool hE hI hW1 hW2 hL hLP hSg hAx
      (DeterministicRule.Der.ofCDer d) inner
  | rule hc hs deps ih =>
    exact Proofs.step hE hI hW1 hL hSg hc (hs.mono ih) (valid (.rule hc hs deps))
  | law hl _ _ _ ihT ih ih' =>
    exact (ceqReg_pool_iff hE hI hW1 hL).mpr ⟨ih.1, ih'.1,
      Law.pool hE hI hW1 hL hLP hi hl (fun i hx => (ihT i hx).valid) ih.1 ih'.1⟩

end SSA.OuterSoundness
