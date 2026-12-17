module

public import Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.TotalMode.Defs

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/SoundRunsOrder.lean` at
`8360033b656a3b51a45fcdc93550dac5f49a034f`.
In Krishnaswami’s terminology the total relation “of today” is `scTot`.
See the [total-mode guide](../../../../../../docs/ssa/ssa-v2/krishnaswami-sound-in.md).
-/

public section

namespace SSA.V8360033b

open _root_.SSA.Designated
open _root_.SSA.Designated.Ref hiding CJudg CEffAlg CLaw
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref (CJudg CEffAlg CLaw)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem Proofs.CJudg.safeT_scTot (j : CJudg T 𝓔) : CJudg.SafeT (scTot T) j ↔ j.Safe := by
  cases j with
  | reg μ L r P ε => cases μ <;> exact Iff.rfl
  | lab μ L t M => cases μ <;> exact Iff.rfl
  | eqReg b L r r' P => exact Iff.rfl
  | eqLab b L t t' M => exact Iff.rfl

theorem Proofs.Safety.Moded.ToRuns.toRunsPart {𝒮 : Specified.Ref.Safety.Moded T Sg.lift}
    (h : Vff77e904.Ref.Safety.Moded.ToRuns 𝒮 𝓔) :
    Safety.Moded.ToRunsPart 𝒮 𝓔 := by
  intro j hj
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact h _ hj
    | tot => exact hj
  | lab μ L t M =>
    cases μ with
    | part => exact h _ hj
    | tot => exact hj
  | eqReg b L r r' P => exact h _ hj
  | eqLab b L t t' M => exact h _ hj

theorem Proofs.Safety.Moded.ToRuns.safeT_tot {𝒮 : Specified.Ref.Safety.Moded T Sg.lift}
    (h : Vff77e904.Ref.Safety.Moded.ToRuns 𝒮 𝓔)
    (j : CJudg T 𝓔) (hj : CJudg.SafeT (𝒮.rel .tot).toSafeRel j) : CJudg.SafeT (scTot T) j := by
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact hj
    | tot => exact h (.reg .tot L r P ε) hj
  | lab μ L t M =>
    cases μ with
    | part => exact hj
    | tot => exact h (.lab .tot L t M) hj
  | eqReg b L r r' P => exact hj
  | eqLab b L t t' M => exact hj

theorem Proofs.CJudg.SemIn.validT {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {j : CJudg T 𝓔} (h : j.SemIn 𝒮 E) (hS : Safety.Moded.ToRunsPart 𝒮 𝓔) :
    CJudg.ValidT (𝒮.rel .tot).toSafeRel j := by
  cases j with
  | reg μ L r P ε => exact ⟨hS _ h.1, h.2⟩
  | lab μ L t M => exact ⟨hS _ h.1, h.2⟩
  | eqReg b L r r' P =>
    exact ⟨⟨CEqRegRuns.left (E := E b) h, CEqRegRuns.right (E := E b) h⟩, trivial⟩
  | eqLab b L t t' M =>
    exact ⟨⟨CEqLabRuns.left (E := E b) h, CEqLabRuns.right (E := E b) h⟩, trivial⟩

end Ref
end SSA.V8360033b
