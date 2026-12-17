module

public import Silmaril.SSA.KrishnaswamiSoundRuns.RA.SafetyInstOrder.Thms
public import Silmaril.SSA.RunEffectOrder.Thms
import Silmaril.Proofs.SSA.RAStandardOrder.Judgment

/-! Native release–acquire typing with SC run effects and equations.
Independent consequence of Neel Krishnaswami's RA-C and standard run calculus. -/

public section

namespace SSA.RAStandardOrder

open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

variable {A W Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]

section General

variable {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  {T : ThrModel I.toInterpretation N} {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T}
  (R : RAV.Over I.Mt Mem) (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  {E : Bool → SSA.SC.EqSemRuns T} {j : CJudg T 𝓔}

/-- At a typing the native judgment additionally needs RA safety. At an equation
the two judgments use exactly the same SC relation. -/
theorem native_iff :
    j.SemInOrder (Specified.Ref.raSafety R hs) E ↔
      j.SemOrder E ∧ (j.IsTy → j.RSafe R) :=
  Proofs.native_iff R hs

end General

variable (R : RAV.Over (model A).Mt Mem) {K : Bool → SSA.Ref.CRuleD16 → Prop}
  {j : CJudg (thr A) (eff A)}

/-- Every standard derivation gives native RA safety, including both endpoints of
an equation at either flag. The safety clause at a typing retains its mode. -/
theorem rsafe (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) K j) : j.RSafe R :=
  (CJudg.rSafe_iff R j).2 (RunOrder.SC.Std.sound_runs _ d).valid.1

/-- Native RA safety at typings, SC run effects and pool equality at both flags.
There is no restriction on the enabled rules of the standard heap calculus. -/
theorem standard (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) K j) :
    j.SemInOrder (Specified.Ref.raSafety R specs_valid) (fun _ => poolEqRuns A) :=
  (native_iff R specs_valid).mpr ⟨RunEffects.Judgment.standard_semOrder d, fun _ => rsafe R d⟩

/-- Specialize to the actual standard history machine and the unrestricted derivation. -/
theorem standard_all (d : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) j) :
    j.SemInOrder (Specified.Ref.raSafety (RAV.overT A) specs_valid) (fun _ => poolEqRuns A) ∧
      j.RSafe (RAV.overT A) :=
  ⟨standard (RAV.overT A) d.toOn, rsafe (RAV.overT A) d.toOn⟩

/-- Krishnaswami's fork/join in (G1) refutes native read-only invariance
on arbitrary semantic premises, in each mode, even with a current view. -/
theorem not_roInvAtR {U : Type} [NomSepAlg ℕ U] (O : RAV.Over (model ℕ).Mt U) (μ : Mode) :
    ¬ ((Specified.Ref.raSafety (T := thr ℕ) O specs_valid).rel μ).toSafeRel.RoInvAtR μ :=
  Proofs.not_roInvAtR O μ

end SSA.RAStandardOrder
