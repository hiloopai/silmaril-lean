module

public import Silmaril.Wasm.Component.Reference.DirectLift.Root.Defs
public import Silmaril.Wasm.Component.Reference.DirectLift.Init.Defs
import Silmaril.Wasm.Component.Reference.Silent.Thms
import Silmaril.Wasm.Component.Reference.Engine.Core3.Typed.Defs
import Silmaril.Wasm.Component.Reference.HostMap.Thms
import Silmaril.Wasm.Component.Reference.Embedding.Thms

/-! # Deterministic instantiation of a start-free root -/

public section
namespace Silmaril.Proofs.Wasm.Component.Reference.DirectLift.Root

open Silmaril.Wasm Silmaril.Wasm.Component Silmaril.Wasm.Component.Canon Silmaril.Wasm.Component.Engine
  Silmaril.Wasm.Component.Instantiate Silmaril.Wasm.Component.Machine Silmaril.Wasm.Component.Runtime
  Silmaril.Wasm.Component.Reference Silmaril.Wasm.Component.Reference.DirectLift
  Silmaril.Wasm.Component.Reference.DirectLift.Root
open Silmaril.Wasm.Numerics (Profile)

variable {P : Profile} {args : Args} {s t : State}

private def scope (s : State) (P : Profile) : Scope (core3P P) :=
  ⟨s.frame, s.exports.map fun (n, f) => (n, .func f)⟩

private def ready (s : State) (P : Profile) : Machine.Config (core3P P) Unit :=
  readyCfg s.shared {} s.funcs (emptyGarb P)

private def during (s : State) (P : Profile) : Machine.Config (core3P P) Unit :=
  { ready s P with store.nestingDepth := 1 }

private theorem checkModule (u : CStore (core3P P)) (f : Frame (core3P P))
    (n : String) (idx : Nat) (m : Wasm.Module) :
    importTypeCheck (E := core3P P) u f n (.coreModule idx) (.coreModule m) = .ok () := by
  unfold importTypeCheck descEntity?
  dsimp only
  cases f.coreType? idx with
  | none => rfl
  | some x =>
    cases x <;> try rfl
    simp [itemEntity?, pruneEntity, pruneFuel, Types.openInstanceType?,
      Types.presentEach, Types.lookupKey, Types.checkEach]
    rfl

private theorem coreInstance (sc : Scope (core3P P))
    (cfg : Machine.Config (core3P P) Unit) {slot : Nat} {wire : List (String × Nat)}
    {mod : Silmaril.Wasm.Module} {actual : List (core3P P).ExternVal}
    {store : Execution.Core.Store (CanonHost (core3P P))} {ci : (core3P P).Inst}
    (moduleAt : sc.frame.coreModule? slot = some mod)
    (imports : coreImportsFor? cfg.core mod wire sc.frame = some actual)
    (prepared : (core3P P).prepare? cfg.core mod actual = some (store, ci, none)) :
    TRuns (instantiateDef (E := core3P P) callRecurse ⟨0⟩ [] args sc (.coreInstance (.instantiate slot wire)))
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

private def Supplied (args : Args) : Syntax.Definition Wasm.Module → Prop
  | .import_ n desc => ∃ i m, desc = .coreModule i ∧ args.lookup n.name = some (.coreModule m)
  | _ => True

private theorem signatureEq (ft : Syntax.FuncType) :
    resolveFuncType? (scope s P).frame ft = resolveFuncType? s.frame ft := by
  have val : resolveValType? (scope s P).frame = resolveValType? s.frame := by
    funext v
    cases v with
    | prim p => rfl
    | idx i =>
      simp only [resolveValType?, Frame.type?, scope]
      cases h : s.frame.types[i]? with
      | none => erw [h]
      | some ty => erw [h]; cases ty <;> rfl
  have res : resolveOptValType? (scope s P).frame = resolveOptValType? s.frame := by
    funext v
    cases v <;> simp only [resolveOptValType?, val]
  simp only [resolveFuncType?, val, res]

open Execution.Core

private theorem imports_map {H J : Type} (g : H → J) (u : Store H)
    (as_ : List ExternAddr) (ts : List Wasm.Validation.CExternType) :
    externAddrsOk? (Store.mapH g u) as_ ts = externAddrsOk? u as_ ts := by
  have read (addr : ExternAddr) : externAddrType? (Store.mapH g u) addr = externAddrType? u addr := by
    cases addr <;> try rfl
    simp [externAddrType?, Store.mapH, FuncInst.mapH, Option.map_map, Function.comp_def]
  induction as_ generalizing ts with
  | nil => cases ts <;> rfl
  | cons a as_ ih =>
    cases ts with
    | nil => rfl
    | cons t ts => simp only [externAddrsOk?, externAddrOk?, read, ih]

private theorem prepare_map {H J : Type} (g : H → J) {u v : Store H} {m : Wasm.Module}
    {as_ : List ExternAddr} {mi : ModuleInst} (h : Core3.prepareE? u m as_ = some (v, mi, none)) :
    Core3.prepareE? (Store.mapH g u) m as_ = some (Store.mapH g v, mi, none) := by
  obtain ⟨mt, f, start, valid, ok, prep, rfl, _⟩ := Core3.Typed.prepareE?_inv h
  cases start with
  | some x => simp [Core3.prepareE?, valid, ok, prep] at h
  | none =>
    simp only [Core3.prepareE?, valid, imports_map, ok, ↓reduceIte, instantiateOnce?_mapH, prep]
    rfl

private def Typed (u : Store (CanonHost engine)) : Prop :=
  StoreOk (Store.mapH (fun _ => (0 : Nat)) u) ∧
    ∀ f ∈ (Store.mapH (fun _ => (0 : Nat)) u).funcs, ∀ h, f.code ≠ .host h

private theorem prepare_typed {u v : Store (CanonHost engine)} {m : Wasm.Module}
    {as_ : List ExternAddr} {mi : ModuleInst} (h : Core3.prepareE? u m as_ = some (v, mi, none))
    (ok : Typed u) : Typed v := by
  obtain ⟨hs, _, ⟨new, funcs, wasm⟩, _⟩ := Core3.Typed.prepareE?_typed ok.1 (prepare_map _ h)
  refine ⟨hs, ?_⟩
  rw [funcs]
  intro f mem
  rcases List.mem_append.mp mem with old | fresh
  · exact ok.2 f old
  · obtain ⟨_, he⟩ := wasm f fresh
    simp [he]

private theorem stepRun {d : Syntax.Definition Wasm.Module} (h : Root.step? args s d = some t) :
    (Typed s.shared → Typed t.shared) ∧ Supplied args d ∧
    TRuns (instantiateDef (E := core3P P) callRecurse ⟨0⟩ [] args (scope s P) d)
      (during s P) (scope t P) (during t P) := by
  unfold Root.step? at h
  split at h
  · cases h
    exact ⟨id, trivial, TRuns.of_eq _ (instDef_coreModule _ _)⟩
  · cases h
    exact ⟨id, trivial, TRuns.pure _ _⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    split at h
    · cases h
      refine ⟨id, ⟨_, _, rfl, hv⟩, ?_⟩
      simp only [instantiateDef]
      erw [hv]
      refine (TRuns.pure _ _).bind ((TRuns.getStore _).bind ?_)
      refine TRuns.bind (checkImport_run (checkModule _ _ _ _ _) _) ?_
      exact (TRuns.pure _ _).bind (TRuns.pure _ _)
    · cases h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, imps, hi, x, hp, h⟩ := h
    split at h
    · cases h
      exact ⟨prepare_typed hp, trivial, coreInstance (scope s P) (during s P) hm hi hp⟩
    · cases h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨es, he, v, hv, a, ha, rfl⟩ := h
    exact ⟨id, trivial, TRuns.of_eq _ (instDef_alias _ he hv ha)⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ty, ht, rfl⟩ := h
    exact ⟨id, trivial, TRuns.of_eq _ (instDef_func _ ((signatureEq _).trans ht))⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, v, ht, h⟩ := h
    split at h
    · cases h
      refine ⟨id, trivial, ?_⟩
      erw [instDef_lift (scope s P) ha ht]
      exact (TRuns.allocObj ArenaField.funcs (fun _ _ => rfl) _ _).bind (TRuns.pure _ _)
    · cases h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f, hf, rfl⟩ := h
    refine ⟨id, trivial, TRuns.of_eq _ ?_⟩
    erw [instDef_funcExport (scope s P) hf]
    simp only [scope, List.map_append, List.map_cons, List.map_nil]
    rfl
  · cases h

private theorem foldRun {c : Core3Component} (h : c.foldlM (Root.step? args) s = some t) :
    (Typed s.shared → Typed t.shared) ∧ (∀ d ∈ c, Supplied args d) ∧
    TRuns (c.foldlM (instantiateDef (E := core3P P) callRecurse ⟨0⟩ [] args) (scope s P))
      (during s P) (scope t P) (during t P) := by
  induction c generalizing s with
  | nil => cases h; exact ⟨id, by simp, TRuns.foldlM_nil _ _⟩
  | cons d ds ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s', head, tail⟩ := h
    obtain ⟨h₁, hd, head⟩ := stepRun (P := P) head
    obtain ⟨h₂, hs, tail⟩ := ih tail
    exact ⟨h₂ ∘ h₁, List.forall_mem_cons.2 ⟨hd, hs⟩, TRuns.foldlM_cons head tail⟩

private theorem complete {c : Core3Component} (h : ∀ d ∈ c, Supplied args d) :
    argsComplete (E := core3P P) c args = true := by
  unfold argsComplete importNames
  rw [List.all_eq_true]
  intro n mem
  obtain ⟨d, hd, hm⟩ := List.mem_filterMap.1 mem
  specialize h d hd
  split at hm
  · cases hm
    obtain ⟨_, _, _, hv⟩ := h
    erw [hv]
    rfl
  · cases hm

private theorem check {c : Syntax.Component (core3P P).Module} {args : Exports (core3P P)} (h : ∀ d ∈ c, Supplied args d)
    (u : CStore (core3P P)) (f : Frame (core3P P)) :
    precheckImports (E := core3P P) u args f c = .ok () := by
  induction c generalizing f with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨hd, hds⟩ := List.forall_mem_cons.1 h
    have ok : ∃ f', precheckDef (E := core3P P) u args f d = .ok f' := by
      cases d with
      | import_ n desc =>
        obtain ⟨_, _, rfl, hv⟩ := hd
        simp only [precheckDef]
        erw [hv]
        dsimp only
        erw [checkModule]
        exact ⟨_, rfl⟩
      | _ => exact precheckDef_ok u args f (by intro n x h; cases h)
    obtain ⟨opt, ho⟩ := ok
    rw [precheckImports, ho]
    cases opt with
    | none => rfl
    | some f' => exact ih hds f'

private theorem exportMap : funcExports (scope s P).exports = s.exports := by
  simp only [scope, funcExports]
  induction s.exports with
  | nil => rfl
  | cons p ps ih => exact congrArg (p :: ·) ih

private noncomputable abbrev initial (P : Profile) : Machine.Config (core3P P) Unit := initConfig ()

variable {c : Core3Component}

theorem prepare?_typed (h : Root.prepare? c args = some s) :
    StoreOk (Store.mapH (fun _ => (0 : Nat)) s.shared) ∧
      ∀ f ∈ (Store.mapH (fun _ => (0 : Nat)) s.shared).funcs, ∀ tag, f.code ≠ .host tag :=
  (foldRun (P := SingleThreaded.profile SingleThreaded.neverFail) h).1
    ⟨(Core3.Typed.empty_ok Nat).1, by intro f mem; cases mem⟩

private theorem programRun (h : Root.prepare? c args = some s) :
    SRuns (instantiateProg c args : Canon.P (core3P P) Unit _) (initial P)
      [instantiatedObs ⟨0⟩ s.exports] .unit (ready s P) := by
  obtain ⟨_, inputs, defs⟩ := foldRun (P := P) h
  have entry : TRuns (instantiateRootCall c args : Canon.P (core3P P) Unit _)
      { initial P with store := DispatchSt.incNestingSt (initial P).store }
      (⟨0⟩, (scope s P).exports) (during s P) := by
    unfold instantiateRootCall instantiateRoot
    refine (trapIf_run ((congrArg (!·) (complete inputs)).trans rfl) _ _).bind ((TRuns.getStore _).bind ?_)
    refine (checkImport_run (check inputs _ _) _).bind
      ((TRuns.allocObj ArenaField.insts (fun _ _ => rfl) {} _).bind ?_)
    unfold instantiateComponent
    exact (defs.bind (f := fun sc => pure sc.exports) (TRuns.pure _ _)).bind
      (f := fun es => pure ((⟨0⟩ : InstId), es)) (TRuns.pure _ _)
  unfold instantiateProg
  refine SRuns.bind (os₁ := []) (TRuns.modifyStore (f := DispatchSt.incNestingSt) (fun _ => rfl) _) ?_
  refine SRuns.bind (os₁ := []) entry ?_
  dsimp only
  rw [exportMap]
  exact SRuns.bind (os₁ := []) (TRuns.modifyStore (f := DispatchSt.decNestingSt) (fun _ => rfl) _)
    (.emit (.pure _ _))

private theorem readyRun (prof : ProfileKind) (h : Root.prepare? c args = some s) :
    ∃ tr, SRuns.Quiet tr ∧ traceObs tr = [instantiatedObs ⟨0⟩ s.exports] ∧
      DetRunL prof (refHost P).hr (D P)
        { initial P with ctl := [.ofProg none (StepDefs.runProg (instantiateProg c args))] }
        tr (ready s P) := by
  obtain ⟨tr, quiet, obs, run⟩ := (programRun (P := P) h).detRunL (prof := prof) (hr := (refHost P).hr)
    (dispatch := D P) rfl none (fun _ => pure .unit) [] []
  have done : UniqueStep prof (refHost P).hr (D P)
      { ready s P with ctl := [⟨none, .prog (pure .unit), []⟩] } .tau
      (ready s P) :=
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

theorem instantiates_iff {prof : ProfileKind} {cfg : Machine.Config (core3P P) Unit}
    {owner : InstId} {exports : List (String × FuncId)} (h : Root.prepare? c args = some s) :
    Instantiates prof (refHost P).hr (D P) (initConfig ()) c args cfg owner exports ↔
      cfg = readyCfg s.shared {} s.funcs (emptyGarb P) ∧ owner = ⟨0⟩ ∧ exports = s.exports := by
  obtain ⟨tr, quiet, obs, ready⟩ := readyRun prof (P := P) h
  have decode : (traceObs tr).findSome? decodeInstantiated? = some (⟨0⟩, s.exports) := by
    rw [obs, List.findSome?_cons, decodeInstantiated?_instantiatedObs]
  constructor
  · rintro ⟨actual, steps, noHost, ended, _, decoded⟩
    obtain ⟨_, start, run⟩ := Machine.Steps.cons_iff.1 steps
    obtain ⟨rfl, configEq⟩ := detRunL_end ready quiet rfl ((hostRun_inv start) ▸ run) noHost (.inl ended)
    have ids := Option.some.inj (decoded.symm.trans decode)
    exact ⟨configEq, (Prod.mk.inj ids).1, (Prod.mk.inj ids).2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨tr, .cons (.hostRun ⟨rfl, rfl, rfl⟩) ready.toDetRun.steps, noHostEvent quiet, rfl, rfl, decode⟩

end Silmaril.Proofs.Wasm.Component.Reference.DirectLift.Root
