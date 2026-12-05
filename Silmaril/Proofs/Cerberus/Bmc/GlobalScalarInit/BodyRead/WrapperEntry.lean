module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Dynamics.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Dynamics.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Thms
import Silmaril.Cerberus.Core.BoundSequence.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.EntryProofs
open Core Core.Dynamics

local macro "advance " h:term : tactic =>
  `(tactic| refine (SeqReach.next_reaches (by intro o eq; cases eq) $h).trans ?_)

private theorem enterSequences (s : Shape) (file : Program) (fallback : Labels) (env : Env)
    (caller : List Frame) (m : Mem.Concrete.State) :
    SeqReach.Reaches file fallback (s.entryState env caller m)
      ⟨.effectExpr s.innerDynamics env,
       BoundSequence.frames s.control.resultPattern (s.control.transfer () ()) env (s.returnFrames env caller), m⟩ := by
  let c := s.control
  let k := Frame.procedureReturn s.labels :: caller
  let rhs : EE := .mk c.ann.bound (.bound s.innerDynamics)
  let bind : EE := .mk c.ann.resultSeq (.sseq c.resultPattern rhs (c.transfer () ()))
  let prelude : EE := .mk c.ann.epilogueSeq (.sseq (discard c.ann.epilogueDiscard) bind (c.epilogue ()))
  let afterSave := Frame.strongBind (discard c.ann.procedureDiscard) (c.save ()) env :: k
  advance (BoundSequence.enterStrong file fallback m c.ann.procedureSeq (discard c.ann.procedureDiscard)
    prelude (c.save ()) env k)
  advance (BoundSequence.enterStrong file fallback m c.ann.epilogueSeq (discard c.ann.epilogueDiscard)
    bind (c.epilogue ()) env afterSave)
  advance (BoundSequence.enterStrong file fallback m c.ann.resultSeq c.resultPattern rhs
    (c.transfer () ()) env (s.returnFrames env caller))
  exact SeqReach.next_reaches (by intro o eq; cases eq)
    (BoundSequence.enterBound file fallback m c.ann.bound s.innerDynamics env
      (.strongBind c.resultPattern (c.transfer () ()) env :: s.returnFrames env caller))

/-- Positive NA load evaluates the chosen CType and pointer left to right.
The action's focus happens before these operands, not at application. -/
private theorem loadArguments (s : Shape) (file : Program) (fallback : Labels) (env : Env)
    (k : List Frame) (m : Mem.Concrete.State) (ptr : Mem.Concrete.Pointer)
    (found : env.lookup s.load.pointer = some (.object (.pointer ptr))) :
    SeqReach.Reaches file fallback ⟨.effectExpr s.loadExpr env, k, m⟩
      ⟨.apply (.memory .load) [.ctype (intType s.load.objectAnn), .object (.pointer ptr)],
       k, SeqReach.focusMemory s.load.loadAnn m⟩ := by
  let op := Prim.memory .load
  let ty : Val := .ctype (intType s.load.objectAnn)
  let v : Val := .object (.pointer ptr)
  let next := Core.Dynamics.Control.pureExpr s.loadType env
  let k₁ := Frame.arguments op [] [s.loadOperand] env :: k
  let k₂ := Frame.arguments op [ty] [] env :: k
  let fm := SeqReach.focusMemory s.load.loadAnn m
  have start : SeqReach.Reaches file fallback ⟨.effectExpr s.loadExpr env, k, m⟩ ⟨next, k₁, fm⟩ := by
    apply SeqReach.located_next_reaches s.load.loadAnn (by intro o eq; cases eq)
    simp only [Shape.loadExpr, request, requestAux, awaitsScheduling, arguments]
    change (match (if fm.currentLocation == m.currentLocation then Request.next next k₁
        else .next (.setLocation fm.currentLocation next) k₁) with
      | .next (.jumping sym vs env) tail => jump fallback sym vs env tail
      | r => r) = (if fm.currentLocation == m.currentLocation then .next next k₁
        else .next (.setLocation fm.currentLocation next) k₁)
    by_cases h : (fm.currentLocation == m.currentLocation) = true <;> simp [h]
  refine start.trans ?_
  refine (SeqReach.pure_value (file := file) (labels := fallback) s.load.ctypeAnn (.ctype (intType s.load.objectAnn))
    env k₁ fm).trans ?_
  have nextArg : request file fallback ⟨.value ty, k₁, fm⟩ = .next (.pureExpr s.loadOperand env) k₂ := by
    simp [k₁, k₂, request, requestAux, awaitsScheduling]
  advance nextArg
  refine (SeqReach.pure_symbol (file := file) (labels := fallback) s.load.pointerAnn s.load.pointer env v found k₂ fm).trans ?_
  apply SeqReach.next_reaches (by intro o eq; cases eq)
  simp [k₂, op, ty, v, request, requestAux, awaitsScheduling]

theorem entryToLoad (s : Shape) (file : Program) (fallback : Labels) (env : Env)
    (caller : List Frame) (m : Mem.Concrete.State) (ptr : Mem.Concrete.Pointer)
    (global : env.lookup s.load.globalRef = some (.object (.pointer ptr)))
    (pointerKey : s.load.binder.key = s.load.pointer.key) :
    SeqReach.Reaches file fallback (s.entryState env caller m)
      (s.loadState env caller (s.loadMemory m) ptr) := by
  let stack := BoundSequence.frames s.control.resultPattern (s.control.transfer () ()) env (s.returnFrames env caller)
  let child := extendEnv [(s.load.binder, .object (.pointer ptr))] env
  let focused := SeqReach.focusMemory s.load.pureAnn m
  refine (enterSequences s file fallback env caller m).trans ?_
  have weak : SeqReach.Reaches file fallback ⟨.effectExpr s.innerDynamics env, stack, m⟩
      ⟨.effectExpr s.loadExpr child, stack, focused⟩ :=
    SeqReach.wseq_pure_reaches s.load.bodyAnn s.load.pureAnn
      (SeqReach.pure_symbol s.load.globalAnn s.load.globalRef env _ global) rfl stack m
  refine weak.trans (loadArguments s file fallback child stack focused ptr ?_)
  change Finmap.lookup (MapKey.key s.load.pointer) (env.insert s.load.binder (.object (.pointer ptr))) = _
  rw [show MapKey.key s.load.pointer = MapKey.key s.load.binder from pointerKey.symm]
  exact Map.lookup_insert _ _ _

theorem preparedEntryToLoad {typed : TypedFile} {converter fn : Sym} {o : Observations} {env : Env}
    (p : Prepared typed converter fn o env) (file : Program) (fallback : Labels)
    (caller : List Frame) (m : Mem.Concrete.State) :
    let original := entryEnv p.inner.global env
    SeqReach.Reaches file fallback (p.shape.entryState original caller m)
      (p.shape.loadState original caller (p.shape.loadMemory m) p.pointer) := by
  obtain ⟨_, _, _, _, links⟩ := (select_iff _ _ _ _).mp p.selected
  obtain ⟨_, _, _, _, pointerKey, _⟩ := links
  exact entryToLoad p.shape file fallback _ caller m p.pointer p.global_pointer pointerKey

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.EntryProofs
