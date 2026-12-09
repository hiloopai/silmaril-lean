module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Guard.Defs
public import Silmaril.Cerberus.Mem.InitializedInt.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard.Pure
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard.Arena
public import Silmaril.Cerberus.Core.MemoryTrace.Defs
import Silmaril.Cerberus.Core.MemoryTrace.Thms
public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Defs
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Thms
import Silmaril.Cerberus.Mem.InitializedInt.Thms

public section
namespace Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard

open Silmaril.Cerberus Core Core.Dynamics
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
open Silmaril.Compile.Core.Verified.ConvInt
open MemoryTrace IntSlot

private theorem ePlain (e : EE) (env : Env) : Interleave.Plain (.effectExpr e env) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
private theorem pPlain (e : PE) (env : Env) : Interleave.Plain (.pureExpr e env) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
private theorem vPlain (v : Val) : Interleave.Plain (.value v) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩

theorem truthTrace (s : TruthStage) (file : Program) (labels : Labels) (env : Env)
    (m : Mem.Concrete.State) (k : List Frame) (n : Int) (found : env.lookup s.ref = some (specified n)) :
    Local file labels false ⟨.effectExpr s.body env, k, m⟩ []
      ⟨.value (Dynamics.boolean (!(n == 1))), k, SeqReach.focusMemory s.pureAnn (SeqReach.focusMemory s.ann m)⟩ := by
  let target : PE := .mk s.refAnn () (.sym s.ref)
  let focus := SeqReach.focusMemory s.ann m
  let env' := extendEnv [(s.binder, .object (.integer n))] env
  let stack := Frame.effectCase s.branches env :: k
  let tail : EE := .mk s.pureAnn (.pure s.tail)
  have entry : Local file labels false ⟨.effectExpr s.body env,k,m⟩ [] ⟨.pureExpr target env,stack,focus⟩ := by
    apply localFocus file labels s.ann (pPlain _ _)
    simp [TruthStage.body, requestAux, awaitsScheduling, SeqReach.focusMemory, target, stack]
    rfl
  have read : MemoryTrace.Step file labels false ⟨.pureExpr target env,stack,focus⟩ none
      ⟨.value (specified n),stack,focus⟩ :=
    .next (by simp [target, requestAux, awaitsScheduling, found]) (vPlain _)
  have arm : MemoryTrace.Step file labels false ⟨.value (specified n),stack,focus⟩ none
      ⟨.effectExpr tail env',k,focus⟩ :=
    .next (by simp [stack, requestAux, awaitsScheduling, s.selects, tail, env']) (ePlain _ _)
  exact (entry.silentTail read |>.silentTail arm).trans (effectPureLocal file labels s.pureAnn fun _ =>
    truthValue_eval s.tailOK (lookup_one rfl))

theorem branchTrace (file : Program) (labels : Labels) (env : Env) (m : Mem.Concrete.State)
    (k : List Frame) (ann pureAnn : List Annot) (sym : Sym) (yes no : EE) (taken : Bool)
    (found : env.lookup sym = some (Dynamics.boolean taken)) :
    Local file labels false ⟨.effectExpr (.mk ann (.if_ (.mk pureAnn () (.sym sym)) yes no)) env,k,m⟩ []
      ⟨.effectExpr (if taken then yes else no) env,k,SeqReach.focusMemory ann m⟩ := by
  let p : PE := .mk pureAnn () (.sym sym)
  let stack := Frame.effectIf yes no env :: k
  let focus := SeqReach.focusMemory ann m
  have enter : Local file labels false ⟨.effectExpr (.mk ann (.if_ p yes no)) env,k,m⟩ []
      ⟨.pureExpr p env,stack,focus⟩ := by
    apply localFocus file labels ann (pPlain _ _)
    simp [requestAux, awaitsScheduling, SeqReach.focusMemory, stack]
    rfl
  have read : MemoryTrace.Step file labels false ⟨.pureExpr p env,stack,focus⟩ none
      ⟨.value (Dynamics.boolean taken),stack,focus⟩ :=
    .next (by simp [p, requestAux, awaitsScheduling, found]) (vPlain _)
  have go : MemoryTrace.Step file labels false ⟨.value (Dynamics.boolean taken),stack,focus⟩ none
      ⟨.effectExpr (if taken then yes else no) env,k,focus⟩ :=
    .next (by cases taken <;> simp [stack, Dynamics.boolean, requestAux, awaitsScheduling]) (ePlain _ _)
  exact enter.silentTail read |>.silentTail go

/-- From the actual erased procedure entry to the entry of the selected arm,
using the real arenas, weak binders, bound frame, and truth-case continuation.
The arm itself has not run at this endpoint. -/
theorem linkArm {c : ReaderContext} {e : Erased c} (s : SelectedPrefix e)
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
    ∃ m', LinkedStep file labels id addr .read value (e.entry base m id addr)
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
  have plain (b : EE) (en : Env) : Interleave.Plain (.effectExpr b en) :=
    ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  have first : Local file labels false (e.entry base m id addr) []
      ⟨.effectExpr after env,k₁,m⟩ := by
    refine .single (.next ?_ (plain _ _))
    change requestAux file labels m (.effectExpr e.body env) k₀ false = _
    rw [← s.actual]
    simp [Prefix.body, after, k₁, p, requestAux, awaitsScheduling]
  have second : Local file labels false ⟨.effectExpr after env,k₁,m⟩ []
      ⟨.effectExpr p.conditionSeq env,k,m⟩ :=
    .single (.next (by simp [after, k, requestAux, awaitsScheduling]) (plain _ _))
  have cond : Local file labels false ⟨.effectExpr p.conditionSeq env,k,m⟩ []
      ⟨.effectExpr box env,kc,m⟩ :=
    .single (.next (by simp [Prefix.conditionSeq, box, kc, requestAux, awaitsScheduling]) (plain _ _))
  have bound : Local file labels false ⟨.effectExpr box env,kc,m⟩ []
      ⟨.effectExpr p.outer.body env,kb,m⟩ :=
    .single (.next (by simp [box, kb, requestAux, awaitsScheduling]) (plain _ _))
  obtain ⟨mid, hresult, footprint⟩ := outerToBit s.load p.outer file labels base (k := kb)
    p.left_eq p.zeroEffectAnn p.zeroPureAnn p.right_eq initialized (s.comparison.symm ▸ literalFits) runtime
  rw [s.comparison] at hresult
  have valPlain (v : Val) : Interleave.Plain (.value v) :=
    ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  have pop : Local file labels false ⟨.value (specified n),.annotations accesses :: kb,mid⟩ []
      ⟨.value (specified n),kc,mid⟩ :=
    .single (.next (by simp [kb, requestAux, awaitsScheduling])
      (valPlain (specified n)))
  have bindCond : Local file labels false ⟨.value (specified n),kc,mid⟩ []
      ⟨.effectExpr p.testSeq env₁,k,mid⟩ :=
    .single (.next (by simp [kc, Prefix.conditionPat, matchPattern, env₁, requestAux, awaitsScheduling])
      (plain _ _))
  let kt := Frame.strongBind p.testPat p.testBody env₁ :: k
  have enterTruth : Local file labels false ⟨.effectExpr p.testSeq env₁,k,mid⟩ []
      ⟨.effectExpr p.truth.body env₁,kt,mid⟩ :=
    .single (.next (by simp [Prefix.testSeq, kt, requestAux, awaitsScheduling]) (plain _ _))
  let afterTruth := SeqReach.focusMemory p.truth.pureAnn (SeqReach.focusMemory p.truth.ann mid)
  have truthRun := truthTrace p.truth file labels env₁ mid kt n (lookup_one p.conditionKey)
  have bit : Dynamics.boolean (!(n == 1)) = Dynamics.boolean taken := by
    unfold n
    cases taken <;> rfl
  rw [bit] at truthRun
  have bindTest : Local file labels false ⟨.value (Dynamics.boolean taken),kt,afterTruth⟩ []
      ⟨.effectExpr p.testBody env₂,k,afterTruth⟩ :=
    .single (.next (by simp [kt, Prefix.testPat, matchPattern, env₂, requestAux, awaitsScheduling])
      (plain _ _))
  have branch := branchTrace file labels env₂ afterTruth k p.branchAnn p.guardAnn p.guardRef p.yes p.no
    taken (lookup_one p.guardKey)
  have preserve {mem : Mem.Concrete.State} (h : Mem.Concrete.InitializedInt.Holds mem id addr value)
      (ann : List Annot) : Mem.Concrete.InitializedInt.Holds (SeqReach.focusMemory ann mem) id addr value := by
    rw [SeqReach.focusMemory_shape ann mem]
    exact h.location _
  have path := (hresult.pre (first.trans (second.trans (cond.trans bound)))).post
    (pop.trans (bindCond.trans (enterTruth.trans (truthRun.trans (bindTest.trans branch)))))
  exact ⟨_, path, preserve (preserve (preserve footprint _) _) _⟩

theorem tracesArm {c : ReaderContext} {e : Erased c} (s : SelectedPrefix e)
    (file : Program) (labels : Labels) (base : Env) {m : Mem.Concrete.State} {id addr value : Int}
    (initialized : Mem.Concrete.InitializedInt.Holds m id addr value)
    (literalFits : IsInt c.reader.compare) (runtime : isConvInt file c.reader.integerConverter = true) :
    ∃ m', MemoryTrace.Run file labels (e.entry base m id addr) ["Load"] (s.armEntry base m' id addr value) ∧
      Mem.Concrete.InitializedInt.Holds m' id addr value := by
  obtain ⟨m',link,held⟩ := linkArm s file labels base initialized literalFits runtime
  exact ⟨m', link.local.sound, held⟩

end Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard
