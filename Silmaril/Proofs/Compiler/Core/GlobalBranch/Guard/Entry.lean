module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Guard.Defs
public import Silmaril.Cerberus.Mem.InitializedInt.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard.Pure
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard.Arena
import Silmaril.Cerberus.Core.BoundSequence.Thms
import Silmaril.Cerberus.Mem.InitializedInt.Thms

public section
namespace Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard

open Silmaril.Cerberus Core Core.Dynamics
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
open Silmaril.Compile.Core.Verified.ConvInt
open Silmaril.Compile.Core.Verified.ConvInt (IsInt isConvInt lookup_one)

/-- From the actual erased procedure entry to the entry of the selected arm,
using the real arenas, weak binders, bound frame, and truth-case continuation.
The arm itself has not run at this endpoint. -/
theorem reachesArm {c : Capture} {e : Erased c} (s : SelectedPrefix e)
    (file : Program) (labels : Labels) (base : Env) {m : Mem.Concrete.State} {id addr value : Int}
    (initialized : Mem.Concrete.InitializedInt.Holds m id addr value)
    (literalFits : IsInt c.reader.compare) (runtime : isConvInt file c.reader.integerConverter = true) :
    let p := s.spine
    let env := extendEnv [(c.projection.global.name, .object (.pointer (.allocated id addr)))] base
    let taken := value == c.reader.compare
    let some₀ := specified (if taken then 0 else 1)
    let env₁ := extendEnv [(p.condition,some₀)] env
    let env₂ := extendEnv [(p.guardSym,Dynamics.boolean taken)] env₁
    let k := [.strongBind p.afterBranchPat p.ret env, .strongBind p.procedurePat p.save env,
      .procedureReturn (Map.ofList (saves e.body).reverse)]
    ∃ m', SeqReach.Reaches file labels (e.entry base m id addr)
        ⟨.effectExpr (if taken then p.yes else p.no) env₂,k,m'⟩ ∧
      Mem.Concrete.InitializedInt.Holds m' id addr value := by
  dsimp only
  let p := s.spine
  let env := extendEnv [(c.projection.global.name, .object (.pointer (.allocated id addr)))] base
  let taken := value == c.reader.compare
  let n : Int := if taken then 0 else 1
  let env₁ := extendEnv [(p.condition,specified n)] env
  let env₂ := extendEnv [(p.guardSym,Dynamics.boolean taken)] env₁
  let k₀ : List Frame := [.procedureReturn (Map.ofList (saves e.body).reverse)]
  let after : EE := .mk p.afterBranchAnn (.sseq p.afterBranchPat p.conditionSeq p.ret)
  let k₁ := Frame.strongBind p.procedurePat p.save env :: k₀
  let k := Frame.strongBind p.afterBranchPat p.ret env :: k₁
  let kc := Frame.strongBind p.conditionPat p.testSeq env :: k
  let kb := Frame.bound :: kc
  let box : EE := .mk p.boundAnn (.bound p.outer.body)
  let accesses : List Access := [⟨none, [], false, addr, 4⟩]
  have first : SeqReach.Reaches file labels (e.entry base m id addr)
      ⟨.effectExpr after env,k₁,m⟩ := by
    apply SeqReach.next_reaches (by intro o h; cases h)
    change request file labels ⟨.effectExpr e.body env,k₀,m⟩ = _
    rw [← s.actual]
    exact BoundSequence.enterStrong file labels m p.procedureAnn p.procedurePat after p.save env k₀
  have second : SeqReach.Reaches file labels ⟨.effectExpr after env,k₁,m⟩
      ⟨.effectExpr p.conditionSeq env,k,m⟩ :=
    SeqReach.next_reaches (by intro o h; cases h)
      (BoundSequence.enterStrong file labels m p.afterBranchAnn p.afterBranchPat p.conditionSeq p.ret env k₁)
  have cond : SeqReach.Reaches file labels ⟨.effectExpr p.conditionSeq env,k,m⟩
      ⟨.effectExpr box env,kc,m⟩ :=
    SeqReach.next_reaches (by intro o h; cases h)
      (BoundSequence.enterStrong file labels m p.conditionSeqAnn p.conditionPat box p.testSeq env k)
  have bound : SeqReach.Reaches file labels ⟨.effectExpr box env,kc,m⟩
      ⟨.effectExpr p.outer.body env,kb,m⟩ :=
    SeqReach.next_reaches (by intro o h; cases h)
      (BoundSequence.enterBound file labels m p.boundAnn p.outer.body env kc)
  obtain ⟨mid, hresult, footprint⟩ := outerToBit s.load p.outer file labels base (k := kb)
    p.left_eq p.zeroEffectAnn p.zeroPureAnn p.right_eq initialized (s.comparison.symm ▸ literalFits) runtime
  rw [s.comparison] at hresult
  have pop : SeqReach.Reaches file labels ⟨.value (specified n),.annotations accesses :: kb,mid⟩
      ⟨.value (specified n),kc,mid⟩ :=
    SeqReach.next_reaches (by intro o h; cases h) (BoundSequence.finishBound file labels mid _ accesses kc)
  have bindCond : SeqReach.Reaches file labels ⟨.value (specified n),kc,mid⟩
      ⟨.effectExpr p.testSeq env₁,k,mid⟩ := SeqReach.strong_bind_reaches rfl k mid
  let kt := Frame.strongBind p.testPat p.testBody env₁ :: k
  have enterTruth : SeqReach.Reaches file labels ⟨.effectExpr p.testSeq env₁,k,mid⟩
      ⟨.effectExpr p.truth.body env₁,kt,mid⟩ :=
    SeqReach.next_reaches (by intro o h; cases h)
      (BoundSequence.enterStrong file labels mid p.testSeqAnn p.testPat p.truth.body p.testBody env₁ k)
  let afterTruth := SeqReach.focusMemory p.truth.pureAnn (SeqReach.focusMemory p.truth.ann mid)
  have truthRun := truthReaches p.truth file labels env₁ mid kt n (lookup_one p.conditionKey)
  have bit : Dynamics.boolean (!(n == 1)) = Dynamics.boolean taken := by
    unfold n
    cases taken <;> rfl
  rw [bit] at truthRun
  have bindTest : SeqReach.Reaches file labels ⟨.value (Dynamics.boolean taken),kt,afterTruth⟩
      ⟨.effectExpr p.testBody env₂,k,afterTruth⟩ := SeqReach.strong_bind_reaches rfl k afterTruth
  have branch := SeqReach.effect_if_reaches (file := file) (labels := labels) p.branchAnn
    (yes := p.yes) (no := p.no) taken
    (SeqReach.pure_symbol p.guardAnn p.guardRef env₂ _ (lookup_one p.guardKey)) k afterTruth
  have preserve {mem : Mem.Concrete.State} (h : Mem.Concrete.InitializedInt.Holds mem id addr value)
      (ann : List Annot) : Mem.Concrete.InitializedInt.Holds (SeqReach.focusMemory ann mem) id addr value := by
    rw [SeqReach.focusMemory_shape ann mem]
    exact h.location _
  exact ⟨_, first.trans (second.trans (cond.trans (bound.trans ((Interleave.reaches_of_local file labels hresult).trans
    (pop.trans (bindCond.trans (enterTruth.trans (truthRun.trans (bindTest.trans branch))))))))),
    preserve (preserve (preserve footprint _) _) _⟩

end Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard
