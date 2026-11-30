module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Categorical.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Comparison.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.CfgEta.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithProjectionReturnsAndUnitEta.WithBranchBinding.Thms

/-! # Reflection at the original finite exit list -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit

open CategoryTheory
open Region (HasType packedExitType unpackExits unpackExits_valueFamily)
open Region.Paper.WithProjectionReturnsAndUnitEta.WithBranchBinding (mapSeed)
open Positional.Capture (ReplayEqv reify_equiv_finite bindBranchArguments_replay)
open LetCase.Structural.Finite (Context Types StructuralContext equiv_iff_traceArrow_eq)
open LetCase.Structural.Reply (traceArrow)
open LetSeq.StraightLine.Structural.Categorical (traceJ traceTypes traceInstructions)
open LambdaSSA.Semantics.Categorical
open SingletonDispatcher (labelInject_payload)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

variable {Φ : Type} [LetCase.Structural.Finite.Signature Φ] {n : Nat} {β : Context n} {L : LCtx Types}

private theorem replay_unpack {r s : Region Φ} (hr : HasType β.toList r L) (hs : HasType β.toList s L)
    (eq : ReplayEqv false β.toList r.bindBranchArguments.packExits s.bindBranchArguments.packExits
      [packedExitType L]) :
    ReplayEqv false β.toList r s L := by
  have post := eq.lsubstPost hr.bindBranchArguments.packExits hs.bindBranchArguments.packExits
    (fun _ _ hi => (unpackExits_valueFamily (Φ := Φ) β.toList L hi).hasType)
  have bindLeft : ReplayEqv false β.toList r r.bindBranchArguments L :=
    mapSeed Or.inl (bindBranchArguments_replay hr)
  have bindRight : ReplayEqv false β.toList s s.bindBranchArguments L :=
    mapSeed Or.inl (bindBranchArguments_replay hs)
  exact bindLeft.trans ((Region.Paper.Extension.Eqv.paper (.cfgEta (.native hr.unpack_packExits_afterBinding.symm))).trans
    (post.trans ((Region.Paper.Extension.Eqv.paper (.cfgEta (.native hs.unpack_packExits_afterBinding))).trans bindRight.symm)))

theorem replay_of_trace_proof (input : StructuralContext β) (p q : FiniteExit Φ L β)
    (eq : let := traceInstructions (α := Empty) (Φ := Φ)
          denoteRegion (traceJ (α := Empty) (Φ := Φ)) (traceTypes Empty) p.toSSA_hasType =
            denoteRegion (traceJ (α := Empty) (Φ := Φ)) (traceTypes Empty) q.toSSA_hasType) :
    ReplayEqv false β.toList p.toSSA q.toSSA L := by
  let := traceInstructions (α := Empty) (Φ := Φ)
  let := Native.trace_region_coherent (Φ := Φ)
  let J := traceJ (α := Empty) (Φ := Φ)
  let M := traceTypes Empty
  have packed := congrArg (fun f => f ≫ J.map (packLabelExit M L)) eq
  rw [← denote_encode J M p, ← denote_encode J M q,
    Code.denote_toSSA J M p.encode (rfl : At [packedExitType L] 0 _),
    Code.denote_toSSA J M q.encode (rfl : At [packedExitType L] 0 _)] at packed
  have result := congrArg (fun f => f ≫ J.map (singletonLabelPayload M (packedExitType L))) packed
  simp only [Category.assoc, ← J.map_comp, labelInject_payload, J.map_id, Category.comp_id] at result
  let := contextMap_isIso M β
  have emitted := (cancel_epi (J.map (contextMap M β))).mp result
  have finite := equiv_iff_traceArrow_eq input p.encode.toLetCase.2 q.encode.toLetCase.2
  unfold traceArrow LetIter.Semantics.Categorical.denoteOfType at finite
  rw [Native.denote_caseIter J M, Native.denote_caseIter J M] at finite
  have reified := reify_equiv_finite p.encode.toLetCase.2 q.encode.toLetCase.2 (finite.mpr emitted)
  exact replay_unpack p.toSSA_hasType q.toSSA_hasType
    (p.toLetCase_reify.trans (reified.trans q.toLetCase_reify.symm))

theorem replay_iff_trace_proof (input : StructuralContext β) (p q : FiniteExit Φ L β) :
    ReplayEqv false β.toList p.toSSA q.toSSA L ↔
      (let := traceInstructions (α := Empty) (Φ := Φ)
       denoteRegion (traceJ (α := Empty) (Φ := Φ)) (traceTypes Empty) p.toSSA_hasType =
         denoteRegion (traceJ (α := Empty) (Φ := Φ)) (traceTypes Empty) q.toSSA_hasType) :=
  ⟨fun h =>
    let := traceInstructions (α := Empty) (Φ := Φ)
    let := Native.trace_region_coherent (Φ := Φ)
    Positional.Capture.ReplayEqv.sound (traceJ (α := Empty) (Φ := Φ)) (traceTypes Empty)
      (fun _ _ => ⟨rfl, rfl⟩) h p.toSSA_hasType q.toSSA_hasType,
    replay_of_trace_proof input p q⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit
