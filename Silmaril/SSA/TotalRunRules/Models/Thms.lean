module

public import Silmaril.SSA.TotalRunRules.Sound.Thms
public import Silmaril.SSA.TotalRunRules.Regions.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Std.SoundRunsOrderLaws.Thms
public import Silmaril.SSA.RAErasedRuns.Judgment.Thms

/-! Applications of (P3) and (P4) to Neel Krishnaswami's SC and erased RA models. -/

public section

namespace SSA.TotalRunRules

open Designated Designated.Ref Designated.SC Nom SepAlg
open SSA.Ref (CRuleD16)
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → CRuleD16 → Prop} {E : Bool → SSA.SC.EqSemRuns T}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)

include h0 in
/-- Specialize the weaker choice theorem back to the author's exact law.
Only primitive equations and unrestricted uniformity remain to be supplied. -/
theorem EquationLaws.pool
    (sat : ∀ b, R b .law → V4b3f8f5b.SC.EqSemRuns.SatOrder (SSA.SC.EqSemRuns.pool T he hi hw hl) 𝓔 Ax b)
    (unif : ∀ b, R b .fixUnif → (SSA.SC.EqSemRuns.pool T he hi hw hl).Unif) :
    EquationLaws 𝓔 Ax R (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl) where
  law := sat
  le _ := SSA.SC.EqSemRuns.pool_inOrder he hi hw hl
  det _ _ := fun _ _ _ tot eff tag _ eq => detReg he hi hw hl h0 eff tag (regQuiet (of_total tot)) eq
  unif := unif
  unifN _ _ := SSA.SC.EqSemRuns.pool_unifN T he hi hw hl

include h0 in
/-- Transport the restricted calculus to the RA relation on erased runs. -/
theorem DerOn.erased {Mem : Type} [NomSepAlg A Mem] (O : RAV.Over I.Mt Mem)
    (spec : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (act : 𝓔.ActValid)
    (laws : EquationLaws 𝓔 Ax R E) {j : CJudg T 𝓔} (d : DerOn Sg.lift 𝓔 Ax R j) :
    V4b3f8f5b.Ref.CJudg.SemInOrder (RAErasedRuns.safety O spec) E j :=
  (RAErasedRuns.sem_iff O spec).2 (d.soundOrder (mach_equivariant_of_over O)
    (mach_noInvent_of_over O) O.sc_w1 (mach_localAct_of_over O) spec act h0 laws)

open Designated.SC.Std

/-- For the standard heap the only remaining equation hypothesis concerns
the permission for full uniformity. Named uniformity is unconditional. -/
theorem EquationLaws.standard (u : ∀ b, R b .fixUnif → (poolEqRuns A).Unif) :
    EquationLaws (eff A) (ax A) R (fun _ => poolEqRuns A) :=
  EquationLaws.pool SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    not_blocked (fun b _ => V4b3f8f5b.SC.Std.satOrder_std_laws b) u

/-- At arbitrary semantic premises, only an actual full uniformity step
requires its model law. No additional guard is needed for partial roInv. -/
theorem standardStep {c : CRuleD16} {j : CJudg (thr A) (eff A)} (mode : PartialInv c j)
    (u : c = .fixUnif → (poolEqRuns A).Unif)
    (st : RunOrder.Ref.CStep (specs A).lift (eff A) (ax A)
      (V4b3f8f5b.Ref.CJudg.SemOrder (fun _ => poolEqRuns A)) c j) :
    V4b3f8f5b.Ref.CJudg.SemOrder (fun _ => poolEqRuns A) j :=
  stepOrder SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    specs_valid (eff_actValid A) not_blocked
    (EquationLaws.standard (R := fun _ k => c = k) (fun _ => u)) rfl mode st

/-- Direct simultaneous induction, with Krishnaswami's mode restriction. -/
theorem DerOn.standard {j : CJudg (thr A) (eff A)}
    (u : ∀ b, R b .fixUnif → (poolEqRuns A).Unif) (d : DerOn (specs A).lift (eff A) (ax A) R j) :
    V4b3f8f5b.Ref.CJudg.SemOrder (fun _ => poolEqRuns A) j :=
  DerOn.soundOrder SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    specs_valid (eff_actValid A) not_blocked (EquationLaws.standard u) d

end SSA.TotalRunRules
