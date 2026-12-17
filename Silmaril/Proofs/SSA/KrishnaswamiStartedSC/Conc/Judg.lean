module

public import Silmaril.SSA.KrishnaswamiStartedSC.Conc.TotClSound.Defs
public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClSafety.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/TotClSound.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded SC guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-sc.md).

Case analysis for the two typing modes and both kinds of equations.
-/

public section

namespace SSA.V933cfb5a.Ref.CJudg.Proofs

open Designated Designated.Ref Designated.SC
open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
  {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W}
  {T : ThrModel I.toInterpretation 𝒩} {𝓔 : V933cfb5a.Ref.CEffAlg T}
  {Sg : Specs I.toInterpretation}

theorem safeT_scTotCl (j : V933cfb5a.Ref.CJudg T 𝓔) : SafeT (scTotCl T) j ↔ Safe j := by
  cases j with
  | reg μ | lab μ => cases μ <;> rfl
  | eqReg | eqLab => rfl

theorem sem_valid {E : Bool → EqSemRuns T} {j : V933cfb5a.Ref.CJudg T 𝓔}
    (h : Sem E j) : Valid j := by
  cases j with
  | reg | lab => exact h
  | eqReg b =>
    exact ⟨⟨CEqRegRuns.left (E := E b) h, CEqRegRuns.right (E := E b) h⟩, trivial⟩
  | eqLab b =>
    exact ⟨⟨CEqLabRuns.left (E := E b) h, CEqLabRuns.right (E := E b) h⟩, trivial⟩

theorem safeLvl_safe {j : V933cfb5a.Ref.CJudg T 𝓔} (h : SafeLvl j) : Safe j := by
  cases j with
  | reg μ =>
    cases μ with
    | part => exact h
    | tot => exact V5f8fd950.Ref.scTotCl_validReg_cl h
  | lab μ =>
    cases μ with
    | part => exact h
    | tot => exact V5f8fd950.Ref.scTotCl_validLab_cl h
  | eqReg | eqLab => exact h

theorem semLvl_sem {E : Bool → EqSemRuns T} {j : V933cfb5a.Ref.CJudg T 𝓔}
    (h : SemLvl E j) : Sem E j := by
  cases j with
  | reg μ L r P ε => exact ⟨safeLvl_safe (j := .reg μ L r P ε) h.1, h.2⟩
  | lab μ L t M => exact ⟨safeLvl_safe (j := .lab μ L t M) h.1, h.2⟩
  | eqReg | eqLab => exact h

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

theorem safeIn_scRunsTotCl (j : V933cfb5a.Ref.CJudg T 𝓔) :
    j.SafeIn (scRunsTotClSafety hE hI hW1 hL hSg) ↔ Safe j := by
  cases j with
  | reg μ | lab μ => cases μ <;> rfl
  | eqReg | eqLab => rfl

theorem semIn_scRunsTotCl {E : Bool → EqSemRuns T} {j : V933cfb5a.Ref.CJudg T 𝓔} :
    j.SemIn (scRunsTotClSafety hE hI hW1 hL hSg) E ↔ Sem E j := by
  cases j with
  | reg | lab => exact and_congr_left' (safeIn_scRunsTotCl hE hI hW1 hL hSg _)
  | eqReg | eqLab => rfl

end SSA.V933cfb5a.Ref.CJudg.Proofs
