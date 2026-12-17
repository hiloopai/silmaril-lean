module

public import Silmaril.SSA.KrishnaswamiTotalMode.SC.Sound.Thms
public import Silmaril.SSA.KrishnaswamiLocalEnds.Std.TotCl.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.DetConv.Thms

/-!
[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Std/{DetConv,DetOrder,SoundRunsOrder,SoundRunsOrderLaws,TotCl}.lean`
at `1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172`.

Use `SSA.TotalMode.SC.Std.CDerOn.sound_std` for Decision 76. The suffix
`_lvl` selects the previous conclusion. Both use the same derivations.
See the [guide](../../../../docs/ssa/ssa-v2/krishnaswami-total-mode-sc.md).
-/

public section

namespace SSA.TotalMode.SC.Std

export SSA.Designated.SC.Std (thr specs ax poolEqRuns)
export SSA.Vff77e904.SC.Std (eff)
export SSA.Vf103e7f4.SC.Std (satOrderIn_totCl_std)
export SSA.Vaa55df56.SC.Std (detSoundOrderIn_totCl_std)

namespace CEq

export SSA.Va743ddf4.SC.Std.CEq (sound_std)

end CEq

namespace CDerOn

export SSA.Va743ddf4.SC.Std.CDerOn (reg_std)

/-- The previous standard theorem parameterized by both laws and determinism. -/
alias sound_std_ofLaws_lvl := SSA.Va743ddf4.SC.Std.CDerOn.sound_std_ofLaws

/-- Derive level-indexed determinism by conversion, retaining the law premise. -/
alias sound_std_ofLaws_ofConv_lvl := SSA.Va743ddf4.SC.Std.CDerOn.sound_std_ofLaws_ofConv

/-- Use the standard laws and a supplied level-indexed determinism proof. -/
alias sound_std_ofDet_lvl := SSA.Va743ddf4.SC.Std.CDerOn.sound_std_ofDet

/-- Use the standard laws and a supplied deterministic conversion. -/
alias sound_std_ofConv_lvl := SSA.Va743ddf4.SC.Std.CDerOn.sound_std_ofConv

open Designated Designated.Ref
open SSA.Ref (CRuleD16)
open SSA.Std (equivariantD16 noInventD16 localActD16 sigD16)
open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {R : Bool → CRuleD16 → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
include hU

/-- The original level-indexed conclusion remains available with the same uniformity guard. -/
theorem sound_std_lvl {j : Ref.CJudg (thr 𝔸) (eff 𝔸)}
    (h : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    Ref.CJudg.SemLvl (fun _ => poolEqRuns 𝔸) j :=
  Va743ddf4.SC.Std.CDerOn.sound_std hU h

/-- The standard model supplies the hereditary laws and determinism. Full
uniformity is required at each flag where the rule set enables `fixUnif`. -/
theorem sound_std {j : Ref.CJudg (thr 𝔸) (eff 𝔸)}
    (h : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    Ref.CJudg.Sem (fun _ => poolEqRuns 𝔸) j :=
  (Ref.CJudg.semIn_scRunsTotCl equivariantD16 noInventD16 Heap.w1 localActD16
    Designated.SC.Std.specs_valid).1 (Vf103e7f4.SC.Std.CDerOn.sound_std_totCl hU h)

/-- The default result for a total standard region also includes its effect clause. -/
theorem regT_std {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (Ref.scTotCl (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  sound_std hU h

end CDerOn
end SSA.TotalMode.SC.Std

namespace SSA.TotalMode.SC

/-! Standard-model entry points for the selected reading. -/

export SSA.TotalMode.SC.Std.CDerOn (sound_std sound_std_lvl regT_std reg_std)

end SSA.TotalMode.SC
