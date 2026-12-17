module

public import Silmaril.SSA.LoopObservation.Defs
public import Silmaril.SSA.LoopObservation.Projection.Thms
public import Silmaril.SSA.LoopObservation.Example.Defs
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolThr.Thms
import Silmaril.Proofs.SSA.LoopObservation.Semantic
import Silmaril.Proofs.SSA.LoopObservation.Example
import Silmaril.Proofs.SSA.LoopObservation.Premises
import Silmaril.Proofs.SSA.LoopObservation.Domain

/-! # Necessary observation tests for Krishnaswami's loop simulation
See `docs/ssa/ssa-v2/comparisons/loop-retraction.md`. -/

public section

namespace SSA.LoopRetraction.Observation

open Designated Designated.Ref SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m : S.LTy} {P : S.CTy}
  {E : CEffAlg T} {Ax : CAx T} {Sg : Specified.Ref.OpSpecs T} {j : CJudg T E}

/-- For this test every prefix sees the first round of the inserted loop. -/
theorem first_round (h : CTm T Γ ξ m P) (s : CTm T Γ ξ l (.lab k))
    (t : CTm T Γ ξ (.prod k m) (.lab m)) (γ : I.env Γ) (a : Arg I P) (w : W) :
    Admits (h.ssubst (.fix s t)) γ a w ↔ Admits (h.ssubst t) γ a w :=
  Proofs.first_round h s t γ a w

/-- Every historical derivation passes the test. This includes both sides
of equations even when the rule does not check both typings. -/
theorem necessary (d : Lockset.Ref.CDer Sg E Ax j) : Bound j :=
  Proofs.necessary d

/-- The inclusion of revised laws in the historical table preserves the
judgment, specifications, effects and user axioms. -/
theorem necessaryRun (d : RunOrder.Ref.CDer Sg E Ax j) : Bound j :=
  necessary d.toHistorical

end SSA.LoopRetraction.Observation

namespace SSA.LoopRetraction.Observation.Example

open Designated Designated.Ref Designated.SC.Std
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]
  {Sg : Specified.Ref.OpSpecs (thr A)} {Ax : CAx (thr A)} {E : CEffAlg (thr A)}

/-- Both equations at either flag, all five total typings, pure and
name-preserving projection, and the first two composite typings. -/
theorem premisesRun (b : Bool) : Premises A (RunOrder.Ref.CDerOn Sg (eff A) Ax Rules) b :=
  Proofs.premisesRun b

/-- The historical derivation uses the very same rules. -/
theorem premises (b : Bool) : Premises A (Lockset.Ref.CDerOn Sg (eff A) Ax Rules) b :=
  Proofs.premises b

/-- The missing test in case (b) is the typing of the substituted target. -/
theorem fails : ¬ LabBound ((h A).ssubst (loop A)) (M A) :=
  Proofs.fails

variable {K : LTyR (thr A).parts [] U} {y : CTm (thr A) [] .nil U (.lab U)}

/-- No mode, exit specification or choice of effect algebra suffices. -/
theorem no_typing (μ : Mode) : ¬ Lockset.Ref.CDer Sg E Ax (.lab μ K ((h A).ssubst (loop A)) (M A)) :=
  fun d => fails (necessary d)

theorem no_typingRun (μ : Mode) : ¬ RunOrder.Ref.CDer Sg E Ax (.lab μ K ((h A).ssubst (loop A)) (M A)) :=
  fun d => no_typing μ d.toHistorical

/-- Excludes the conclusion for `y = loop A`, even with all
historical rules available. Independent of the table of user axioms. -/
theorem no_equation (b : Bool) : ¬ Lockset.Ref.CDer Sg E Ax (.eqLab b K y ((h A).ssubst (loop A)) (M A)) :=
  fun d => fails (necessary d).2

/-- No derivation with the revised laws either. -/
theorem no_equationRun (b : Bool) : ¬ RunOrder.Ref.CDer Sg E Ax (.eqLab b K y ((h A).ssubst (loop A)) (M A)) :=
  fun d => no_equation b d.toHistorical

/-- Allowing independent effects in the §4.1 presupposition does not help. -/
theorem no_endpoint : ¬ Endpoint (Lockset.Ref.CDer Sg E Ax) K ((h A).ssubst (loop A)) (M A) := by
  rintro ⟨_, _, _, he, d⟩
  exact fails fun γ x w hw => necessary d γ x w (by rwa [LTyR.at_eq_of_set_eq he])

theorem no_endpointRun : ¬ Endpoint (RunOrder.Ref.CDer Sg E Ax) K ((h A).ssubst (loop A)) (M A) := by
  rintro ⟨u, v, hu, hv, d⟩
  exact no_endpoint (Sg := Sg) (E := E) (Ax := Ax) ⟨u, v, hu, hv, d.toHistorical⟩

/-- With substitution-closed laws the entering map needs read-only
invariance. Otherwise S4 would type the impossible target. -/
theorem needs_invariance (laws : Designated.Ref.CLaw.SubstClosed (eff A) Ax)
    {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (d : Lockset.Ref.CDerOn Sg (eff A) Ax R (.lab .part (M A) (h A) (M A))) : R false .roInv := by
  by_contra no
  have dx := (premises (Sg := Sg) (Ax := Ax) false).projected.toCDer
  exact no_typing .part (d.ssubst_lab_of_noRoInv laws no id dx)

/-- The two terms are semantically equal on all five SC observations. -/
theorem semantic : Designated.SC.CEqLab (RunOrder.SC.Std.poolEq A) (L A) (loop A)
    ((h A).ssubst (loop A)) (M A) :=
  Proofs.semantic

/-- The same entering map works for an immediate exit. The proof of
case (b) uses the name-guarded rule and the revised laws. -/
theorem success (closed : RunOrder.Ref.CLaw.SubstClosed (eff A) Ax) (b : Bool) :
    TypedEq (RunOrder.Ref.CDerOn Sg (eff A) Ax (fun _ _ => True)) b
      (L A) (immediate A) ((h A).ssubst (immediate A)) (M A) :=
  Proofs.success closed b

end SSA.LoopRetraction.Observation.Example
