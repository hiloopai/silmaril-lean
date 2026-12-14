module

public import Silmaril.Wasm.Component.Reference.DirectLift.Init.Defs
import Silmaril.Wasm.Component.Reference.DirectLift.Thms
import Silmaril.Wasm.Component.Reference.Silent.Thms
import Silmaril.Wasm.Component.Reference.Embedding.Thms

public section

namespace Silmaril.Proofs.Wasm.Component.Reference.DirectLift

open Silmaril.Wasm Silmaril.Wasm.Component Silmaril.Wasm.Component.Canon Silmaril.Wasm.Component.Engine
  Silmaril.Wasm.Component.Instantiate Silmaril.Wasm.Component.Machine
  Silmaril.Wasm.Component.Reference Silmaril.Wasm.Component.Reference.DirectLift
  Silmaril.Wasm.Component.Runtime Silmaril.Wasm.Execution.Core
open Silmaril.Wasm.Component.Validation (CoreTypeSlot)
open Silmaril.Wasm.Numerics (Profile)
open Silmaril.Wasm.Game Silmaril.Wasm.SingleThreaded

private theorem coreInstance {P : Profile} (sc : Scope (core3P P))
    (cfg : Machine.Config (core3P P) Unit) {slot : Nat} {wire : List (String × Nat)}
    {mod : Silmaril.Wasm.Module} {actual : List (core3P P).ExternVal}
    {store : Store (CanonHost (core3P P))} {ci : (core3P P).Inst}
    (moduleAt : sc.frame.coreModule? slot = some mod)
    (imports : coreImportsFor? cfg.core mod wire sc.frame = some actual)
    (prepared : (core3P P).prepare? cfg.core mod actual = some (store, ci, none)) :
    TRuns (instantiateDef callRecurse ⟨0⟩ [] [] sc (.coreInstance (.instantiate slot wire)))
      cfg { sc with frame := { sc.frame with
        coreInstances := sc.frame.coreInstances ++ [(core3P P).exports ci] } }
      { cfg with core := store } := by
  have run : TRuns (instantiateCore ⟨0⟩ sc.frame slot wire : Canon.P (core3P P) Unit _)
      cfg ((core3P P).exports ci) { cfg with core := store } := by
    unfold instantiateCore
    rw [moduleAt]
    refine (TRuns.pure _ cfg).bind ((TRuns.readCore cfg).bind ?_)
    erw [show coreImportsWith? (CoreEngine.view _ cfg.core).externType? _ _ _ = some _ from imports]
    refine (TRuns.pure _ cfg).bind ?_
    dsimp only
    rw [show (CoreEngine.view _ cfg.core).prepare? mod actual = some (CoreEngine.exports _ ci, none) by
      simp only [CoreEngine.view, prepared]
      rfl]
    dsimp only
    have reached : prepareCore cfg.core mod actual = store := by unfold prepareCore; rw [prepared]
    rw [← reached]
    exact (TRuns.prepareOp mod actual cfg).bind
      (f := fun _ => pure ((core3P P).exports ci)) (TRuns.pure _ _)
  exact run.bind (TRuns.pure _ _)

private theorem resolveSignature {P : Profile} (w : DirectWire) (f : Frame (core3P P)) :
    resolveFuncType? f w.signature = some w.liftType := by
  have params : ∀ xs : List (String × Syntax.Prim),
      (xs.map fun (name, ty) => (name, Syntax.VT.prim ty)).mapM
        (fun (name, ty) => (name, ·) <$> resolveValType? f ty) =
          some (xs.map fun (name, ty) => (name, primType ty)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      rw [List.map_cons, List.mapM_cons, ih, List.map_cons]
      rfl
  unfold DirectWire.signature DirectWire.liftType resolveFuncType?
  dsimp only
  rw [params]
  cases w.result <;> rfl

private theorem typeStep {P : Profile} (w : DirectWire) (sc : Scope (core3P P)) :
    instantiateDef (σ := Unit) callRecurse ⟨0⟩ [] [] sc (.type (.func w.signature)) =
      pure { sc with frame := { sc.frame with types := sc.frame.types ++ [.func w.liftType] } } := by
  simp only [instantiateDef, staticType?, resolveSignature, Option.map_some, need, orTrap, pure_bind,
    pushEntry, Frame.push]

private noncomputable abbrev initial (P : Profile) : Machine.Config (core3P P) Unit := initConfig ()

private abbrev Decls := Option (List Syntax.CoreModuleDecl)

private def root (w : DirectWire) : Decls → Core3Component
  | none => w.component
  | some ds => w.importing ds

private def actuals (w : DirectWire) (P : Profile) : Decls → Exports (core3P P)
  | none => []
  | some _ => w.moduleArg P

private theorem tailRun {w : DirectWire} {P : Profile} {shared : Store (CanonHost (core3P P))}
    {addr : Nat} (data : w.Prepared P shared addr)
    (types : List (CoreTypeSlot (core3P P).ExternType)) (args : Exports (core3P P)) :
    ∃ sc, TRuns (w.component.tail.foldlM (instantiateDef callRecurse ⟨0⟩ [] args)
      { frame := { Frame.empty with coreModules := [w.provider], coreTypes := types } })
      { initial P with store := { (initial P).store with insts := [{}], nestingDepth := 1 } } sc
      { w.ready shared addr with store := { (w.ready shared addr).store with nestingDepth := 1 } } ∧
      sc.exports = [(w.exportName, .func ⟨0⟩)] := by
  let start := { initial P with store := { (initial P).store with insts := [{}], nestingDepth := 1 } }
  change ∃ sc, TRuns _ start sc _ ∧ _
  unfold DirectWire.component
  let finished : Scope (core3P P) :=
    { frame := { w.providerFrame data.providerInst with
        coreInstances := [(core3P P).exports data.providerInst, (core3P P).exports data.consumerInst]
        coreTypes := types
        coreFuncs := [addr]
        types := [.func w.liftType]
        funcs := [⟨0⟩, ⟨0⟩] }
      exports := [(w.exportName, .func ⟨0⟩)] }
  refine ⟨finished, ?_, rfl⟩
  · have noImports : coreImportsFor? start.core w.provider []
        { (Frame.empty : Frame (core3P P)) with coreModules := [w.provider], coreTypes := types } = some [] := by
      unfold coreImportsFor?
      rw [data.providerImports]
      rfl
    refine TRuns.foldlM_cons (coreInstance _ start rfl noImports data.provide) ?_
    refine TRuns.foldlM_cons (TRuns.of_eq _ (instDef_coreModule _ _)) ?_
    refine TRuns.foldlM_cons (coreInstance _ _ rfl data.resolve data.consume) ?_
    refine TRuns.foldlM_cons (TRuns.of_eq _ (instDef_alias _ rfl data.lookup rfl)) ?_
    refine TRuns.foldlM_cons (TRuns.of_eq _ (typeStep w _)) ?_
    refine TRuns.foldlM_cons
      (sc₁ := { finished with frame := { finished.frame with funcs := [⟨0⟩] }, exports := [] })
      (m₁ := { w.ready shared addr with store := { (w.ready shared addr).store with nestingDepth := 1 } }) ?_ ?_
    · let beforeLift : Scope (core3P P) :=
        { finished with frame := { finished.frame with funcs := [] }, exports := [] }
      change TRuns (instantiateDef callRecurse ⟨0⟩ [] [] beforeLift (.canon (.lift 0 [] 0))) _ _ _
      rw [instDef_lift beforeLift (cf := 0) (ft := 0) (a := addr) (t := w.liftType) rfl rfl]
      exact (TRuns.allocObj ArenaField.funcs (fun _ _ => rfl) _ _).bind (TRuns.pure _ _)
    · exact TRuns.foldlM_cons (TRuns.of_eq _ (instDef_funcExport _ rfl)) (TRuns.foldlM_nil _ _)

private theorem checkModule {P : Profile} (s : CStore (core3P P)) (w : DirectWire) :
    importTypeCheck s { Frame.empty with coreTypes := [.module_ ⟨[], []⟩] }
      w.importModule (.coreModule 0) (.coreModule w.provider) = .ok () := by
  simp [importTypeCheck, descEntity?, itemEntity?, pruneEntity, Frame.coreType?, pruneFuel,
    Types.openInstanceType?, Types.presentEach, Types.lookupKey, Types.checkEach]
  rfl

private theorem definitionRun {w : DirectWire} {P : Profile} {shared : Store (CanonHost (core3P P))}
    {addr : Nat} (data : w.Prepared P shared addr) (ds : Decls) :
    ∃ sc, TRuns ((root w ds).foldlM (instantiateDef callRecurse ⟨0⟩ [] (actuals w P ds)) {})
      { initial P with store := { (initial P).store with insts := [{}], nestingDepth := 1 } } sc
      { w.ready shared addr with store := { (w.ready shared addr).store with nestingDepth := 1 } } ∧
      sc.exports = [(w.exportName, .func ⟨0⟩)] := by
  cases ds with
  | none =>
    obtain ⟨sc, run, es⟩ := tailRun data [] []
    exact ⟨sc, TRuns.foldlM_cons (TRuns.of_eq _ (instDef_coreModule {} _)) run, es⟩
  | some decls =>
    obtain ⟨sc, run, es⟩ := tailRun data [.module_ ⟨[], []⟩] (w.moduleArg P)
    refine ⟨sc, TRuns.foldlM_cons (TRuns.pure _ _) (TRuns.foldlM_cons ?_ run), es⟩
    simp only [instantiateDef, actuals, DirectWire.moduleArg, List.lookup_cons, beq_self_eq_true]
    refine (TRuns.pure _ _).bind ((TRuns.getStore _).bind ?_)
    refine TRuns.bind (checkImport_run (checkModule _ w) _) ?_
    exact (TRuns.pure _ _).bind (TRuns.pure _ _)

private theorem programRun {w : DirectWire} {P : Profile} {shared : Store (CanonHost (core3P P))}
    {addr : Nat} (data : w.Prepared P shared addr) (ds : Decls) :
    SRuns (instantiateProg (root w ds) (actuals w P ds) : Canon.P (core3P P) Unit _) (initial P)
      [instantiatedObs ⟨0⟩ w.exportMap] .unit (w.ready shared addr) := by
  obtain ⟨sc, defs, exports⟩ := definitionRun data ds
  have complete : argsComplete (root w ds) (actuals w P ds) = true := by
    cases ds <;> simp [root, actuals, DirectWire.component, DirectWire.importing,
      DirectWire.moduleArg, argsComplete, importNames]
  have noImport : NoImport w.component := by
    intro definition member name desc
    simp only [DirectWire.component, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h <;> rw [h] <;> intro h <;> cases h
  have checked (s : CStore (core3P P)) :
      precheckImports s (actuals w P ds) Frame.empty (root w ds) = .ok () := by
    cases ds with
    | none => exact precheckImports_ok _ [] _ _ noImport
    | some decls =>
      simp only [root, actuals, DirectWire.importing, DirectWire.moduleArg, precheckImports,
        precheckDef, List.lookup_cons, beq_self_eq_true]
      erw [checkModule s w]
      change precheckImports s (w.moduleArg P)
        { Frame.empty with coreTypes := [.module_ ⟨[], []⟩] } w.component.tail = .ok ()
      exact precheckImports_ok _ _ _ _ (fun d hd => noImport d (List.mem_of_mem_tail hd))
  have entry : TRuns (instantiateRootCall (root w ds) (actuals w P ds) : Canon.P (core3P P) Unit _)
      { initial P with store := DispatchSt.incNestingSt (initial P).store }
      (⟨0⟩, sc.exports)
      { w.ready shared addr with store := { (w.ready shared addr).store with nestingDepth := 1 } } := by
    unfold instantiateRootCall instantiateRoot
    refine (trapIf_run ((congrArg (!·) complete).trans rfl) _ _).bind ((TRuns.getStore _).bind ?_)
    refine (checkImport_run (checked _) _).bind
      ((TRuns.allocObj ArenaField.insts (fun _ _ => rfl) {} _).bind ?_)
    unfold instantiateComponent
    exact (defs.bind (f := fun sc => pure sc.exports) (TRuns.pure _ _)).bind
      (f := fun es => pure ((⟨0⟩ : InstId), es)) (TRuns.pure _ _)
  unfold instantiateProg
  refine SRuns.bind (os₁ := []) (TRuns.modifyStore (f := DispatchSt.incNestingSt) (fun _ => rfl) _) ?_
  refine SRuns.bind (os₁ := []) entry ?_
  dsimp only
  rw [exports]
  exact SRuns.bind (os₁ := []) (TRuns.modifyStore (f := DispatchSt.decNestingSt) (fun _ => rfl) _)
    (.emit (.pure _ _))

private theorem readyRun {w : DirectWire} {P : Profile} {shared : Store (CanonHost (core3P P))}
    {addr : Nat} (prof : ProfileKind) (data : w.Prepared P shared addr) (ds : Decls) :
    ∃ tr, SRuns.Quiet tr ∧ traceObs tr = [instantiatedObs ⟨0⟩ w.exportMap] ∧
      DetRunL prof (refHost P).hr (D P)
        { initial P with ctl := [.ofProg none (StepDefs.runProg (instantiateProg (root w ds) (actuals w P ds)))] }
        tr (w.ready shared addr) := by
  obtain ⟨tr, quiet, obs, run⟩ := (programRun data ds).detRunL (prof := prof) (hr := (refHost P).hr)
    (dispatch := D P) rfl none (fun _ => pure .unit) [] []
  have done : UniqueStep prof (refHost P).hr (D P)
      { w.ready shared addr with ctl := [⟨none, .prog (pure .unit), []⟩] } .tau
      (w.ready shared addr) :=
    .of_prog rfl (fun _ _ e => by cases e) (.hostDone (r := .unit) (rest := []) rfl)
  refine ⟨tr ++ [.tau], ?_, ?_, run.trans (.cons rfl done (.refl rfl))⟩
  · intro label member
    rcases List.mem_append.1 member with before | last
    · exact quiet label before
    · exact .inl (List.mem_singleton.1 last)
  · rw [traceObs_append, obs]
    rfl

private theorem noHostEvent {E : CoreEngine} {σ : Type} {tr : List (Label E σ)} (quiet : SRuns.Quiet tr)
    (event : HostEvent E σ) : Label.host event ∉ tr := by
  intro member
  rcases quiet _ member with h | ⟨_, h⟩ <;> cases h

private theorem root_iff {w : DirectWire} {P : Profile} {shared : Store (CanonHost (core3P P))}
    {addr : Nat} {prof : ProfileKind} {cfg : Machine.Config (core3P P) Unit} {owner : InstId}
    {exports : List (String × FuncId)} (data : w.Prepared P shared addr) (ds : Decls) :
    Instantiates prof (refHost P).hr (D P) (initConfig ()) (root w ds) (actuals w P ds) cfg owner exports ↔
      cfg = w.ready shared addr ∧ owner = ⟨0⟩ ∧ exports = w.exportMap := by
  obtain ⟨tr, quiet, obs, ready⟩ := readyRun prof data ds
  have decode : (traceObs tr).findSome? decodeInstantiated? = some (⟨0⟩, w.exportMap) := by
    rw [obs, List.findSome?_cons, decodeInstantiated?_instantiatedObs]
  constructor
  · rintro ⟨actual, steps, noHost, ended, _, decoded⟩
    obtain ⟨_, start, run⟩ := Machine.Steps.cons_iff.1 steps
    obtain ⟨rfl, configEq⟩ := detRunL_end ready quiet rfl ((hostRun_inv start) ▸ run) noHost (.inl ended)
    have ids := Option.some.inj (decoded.symm.trans decode)
    exact ⟨configEq, (Prod.mk.inj ids).1, (Prod.mk.inj ids).2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨tr, .cons (.hostRun ⟨rfl, rfl, rfl⟩) ready.toDetRun.steps, noHostEvent quiet, rfl, rfl, decode⟩

theorem instantiates_iff {w : DirectWire} {P : Profile} {shared : Store (CanonHost (core3P P))}
    {addr : Nat} {prof : ProfileKind} {cfg : Machine.Config (core3P P) Unit} {owner : InstId}
    {exports : List (String × FuncId)} (data : w.Prepared P shared addr) :
    Instantiates prof (refHost P).hr (D P) (initConfig ()) w.component [] cfg owner exports ↔
      cfg = w.ready shared addr ∧ owner = ⟨0⟩ ∧ exports = w.exportMap :=
  root_iff data none

theorem instantiates_import_iff {w : DirectWire} {P : Profile} {shared : Store (CanonHost (core3P P))}
    {addr : Nat} {prof : ProfileKind} {cfg : Machine.Config (core3P P) Unit} {owner : InstId}
    {exports : List (String × FuncId)} (decls : List Syntax.CoreModuleDecl)
    (data : w.Prepared P shared addr) :
    Instantiates prof (refHost P).hr (D P) (initConfig ()) (w.importing decls) (w.moduleArg P) cfg owner exports ↔
      cfg = w.ready shared addr ∧ owner = ⟨0⟩ ∧ exports = w.exportMap :=
  root_iff data (some decls)

theorem terminalReadbackOfInstantiation {w : DirectWire} {P : Profile} {I : ScalarInstance}
    {shared : Store (CanonHost (core3P P))} {x : SimpleExport} {args : List Silmaril.Wasm.Component.Val}
    {question : I.F.Op} {prof : ProfileKind} {cfg final : Machine.Config (core3P P) Unit}
    {owner : InstId} {exports : List (String × FuncId)} {func : FuncId} {call : Nat} {out : CallOutcome}
    (data : w.Prepared P shared (I.addr question.1)) (abi : Boundary I shared x args question)
    (signature : w.liftType = liftedFt x)
    (init : Instantiates prof (refHost P).hr (D P) (initConfig ()) w.component [] cfg owner exports)
    (named : exports.lookup x.name = some func)
    (ran : Calls prof (refHost P).hr (D P) cfg ⟨call⟩ func (args.map toRefVal) final out) :
    ∃ (core : Execution.Core.Config Nat) (result : Result) (answer : I.F.Ar question),
      Entry.Finishes P Det.noHost
        (invoke (Store.mapH (fun _ => 0) shared) (I.addr question.1) question.2.val) core result ∧
      answer.toResult = result ∧ Reports x out result ∧
      core.store = Store.mapH (fun _ => 0) final.core ∧
      I.Activation P (Store.mapH (fun _ => 0) shared)
        [.inr (.ask question), .inr (.ans question answer)] core.store := by
  obtain ⟨rfl, rfl, rfl⟩ := (instantiates_iff data).1 init
  have functionZero : func = ⟨0⟩ := by
    simp only [DirectWire.exportMap, List.lookup_cons] at named
    split at named
    · exact (Option.some.inj named).symm
    · cases named
  subst func
  have fresh : Garb.Fresh (emptyGarb P) call := by
    constructor <;> intro item member <;> cases member
  refine terminalReadback abi (.inl rfl) fresh ⟨⟨0⟩, named, ?_, ran⟩
  change some (CFuncInst.lifted (E := core3P P) (I.addr question.1) w.liftType {} ⟨0⟩) = _
  rw [signature]

end Silmaril.Proofs.Wasm.Component.Reference.DirectLift
