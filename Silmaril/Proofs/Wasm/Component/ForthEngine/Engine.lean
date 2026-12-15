module

public import Silmaril.Wasm.Component.ForthEngine.Installed.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Ready
import Silmaril.Wasm.Component.ForthEngine.Surface.Thms
import Silmaril.Wasm.Execution.Core.Exec.InstantiateIff

/-! # From resolved Component imports to Core operational readiness -/

public section
namespace Silmaril.Wasm.ForthEngineComponent.Proofs
open Component Component.Reference.DirectLift Component.Runtime Execution.Core Execution.ForthEngine
open Wasm.Validation (CModuleType TypeCtx TyOk ExternTypeOk ExternSub)
open Engine

theorem engine_bound {b : Bounds} {ws : Words.Table} {registered : Bool}
    {maxPages : Option Nat} {core : ByteArray}
    (he : Module.emit b ws registered maxPages = .ok core) :
    ws.length + (Method.all registered).length ≤ 2 ^ 32 := by
  have size : (Method.all registered).length = if registered then 11 else 10 := by
    cases registered <;> rfl
  rw [size]
  exact (Module.checkConfig_iff.mp (Module.build_iff.mp (Module.emit_build he)).1).2.2.1

variable {H : Type} {s : Store H} {w : List (String × Nat)} {f : Instantiate.Frame Root.engine}

private theorem import_ok {imp : String × String × Root.engine.ExternType} {a : Root.engine.ExternVal}
    (h : Instantiate.coreImportFor? (E := Root.engine) s w f imp = some a) :
    externAddrOk? s a imp.2.2.val = true := by
  unfold Instantiate.coreImportFor? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, v, _, ty, hv, h⟩ := h
  split at h
  · rename_i sub
    cases h
    change Core3.externTypeE? s a = some ty at hv
    unfold Core3.externTypeE? at hv
    split at hv
    · rename_i dt he
      split at hv
      · rename_i ok
        cases hv
        simp only [externAddrOk?, he, Bool.and_eq_true]
        exact ⟨ExternTypeOk.check_complete (TyOk.check_complete TypeCtx.ok_empty rfl) imp.2.2.property,
          ExternSub.check_complete TypeCtx.ok_empty rfl (ExternTypeOk.check_sound ok) imp.2.2.property sub⟩
      · cases hv
    · cases hv
  · cases h

private theorem imports_ok {is : List (String × String × Root.engine.ExternType)} {imports : List Root.engine.ExternVal}
    (h : is.mapM (Instantiate.coreImportFor? (E := Root.engine) s w f) = some imports) :
    externAddrsOk? s imports (is.map fun x => x.2.2.val) = true := by
  induction is generalizing imports with
  | nil => cases h; rfl
  | cons d ds ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, hd, _, hs, he⟩ := h
    cases he
    simp only [List.map_cons, externAddrsOk?, Bool.and_eq_true]
    exact ⟨import_ok hd, ih hs⟩

private theorem resolved_ok {m : Wasm.Module} {mt : CModuleType} {imports : List ExternAddr}
    (valid : Wasm.Validation.validate? m = some mt)
    (h : Instantiate.coreImportsFor? (E := Root.engine) s m w f = some imports) :
    externAddrsOk? s imports mt.imports = true := by
  have checked := imports_ok (is := Core3.importTypesE m) h
  have eq := congrArg (List.map (fun x : String × String × Wasm.Validation.CExternType => x.2.2))
    (Core3.importTypesE_eq valid)
  simp only [List.map_map, Function.comp_def] at eq
  have len : m.imports.length = mt.imports.length := by
    have ok := Wasm.Validation.validate?_sound valid
    cases ok with
    | mk _ imports => exact imports.length_eq
  erw [eq, List.map_snd_zip len.ge] at checked
  exact checked

variable {imports : List ExternAddr} {b : Bounds} {ws : Words.Table} {reg : Bool}
  {pages : Option Nat} {P : Numerics.Profile} {host : HostSemantics H}

/-- The only segment, when present, drops its freshly allocated entry. -/
private theorem segment {c : Config H}
    (hc : Execution.Core.Instantiate P host s (Module.engine b ws reg pages) imports c) :
    ∃ t : Store H, initSegments? evalConst? c.store c.frame (Module.engine b ws reg pages) =
      some (t, c.frame) := by
  cases reg
  · exact ⟨_, rfl⟩
  · obtain ⟨_, _, u, v, _, _, _, _, _, _, mi, _, _, refs, alloc, rfl⟩ := hc.run
    change EvalExprss P host _ _ [(Register.declarations ws.length).init] _ _ _ at refs
    cases refs with
    | cons _ tail =>
      cases tail
      obtain ⟨_, _, _, _, _, _, inst, stores⟩ := allocModule?_inv alloc
      have addr : mi.elems = [u.elems.length] := by rw [inst]; rfl
      have es : ∃ e, v.elems = u.elems ++ [e] := by rw [stores]; exact ⟨_, rfl⟩
      obtain ⟨e, he⟩ := es
      have hit : v.elem? { module := mi } ⟨0⟩ = some (u.elems.length, e) := by
        simp [Store.elem?, show (⟨0⟩ : ElemIdx).toNat = 0 from rfl, addr, he]
      refine ⟨v.setElem u.elems.length [], ?_⟩
      have drop : elemDrop? v { module := mi } ⟨0⟩ = some (v.setElem u.elems.length []) := by
        simp [elemDrop?, hit]
      have xe : (Module.engine b ws true pages).elems = [Register.declarations ws.length] := rfl
      simp only [initSegments?, initElem?, xe, List.length_cons, List.length_nil,
        Nat.zero_add, List.range_one, List.zip_cons_cons, List.zip_nil_left, initElemList?,
        initElemSeg?, Register.declarations]
      erw [drop]
      rfl

private theorem fromInstantiate {c : Config H} {mt : CModuleType}
    (hm : Wasm.Validation.validate? (Module.engine b ws reg pages) = some mt)
    (hw : externAddrsOk? s imports mt.imports = true)
    (hc : Execution.Core.Instantiate P host s (Module.engine b ws reg pages) imports c) :
    ∃ t mi, Core3.prepareE? s (Module.engine b ws reg pages) imports = some (t, mi, none) := by
  have run := (prepare?_iff hc.valid).mpr hc
  obtain ⟨⟨a, st⟩, hp, eq⟩ := Option.map_eq_some_iff.mp run
  have nostart : st = none := prepare?_start hp
  subst st
  change a = c at eq
  subst a
  obtain ⟨t, hits⟩ := segment hc
  refine ⟨t, c.frame.module, ?_⟩
  simp only [Core3.prepareE?, hm, hw, ↓reduceIte]
  rw [instantiateOnce?_of_nil rfl]
  simp only [instantiateDirect?, prepareDirect?, hp, hits]

theorem toReady {ready : Entry.Ready H}
    (he : Core3.prepareE? s (Module.engine b ws reg pages) imports =
      some (ready.store, ready.instance_, none)) :
    Entry.ReadyAfter P host ⟨s, Module.engine b ws reg pages, imports⟩ ready := by
  obtain ⟨mt, frame, st, valid, checked, init, inst, _⟩ := Core3.Typed.prepareE?_inv he
  rw [instantiateOnce?_of_nil rfl] at init
  have noStart : st = none := instantiateDirect?_start init
  subst st
  obtain ⟨c, hp, _, hc, run⟩ := instantiateDirect?_sound (P := P) (host := host) init
    ⟨mt.exports, mt.imports, Wasm.Validation.validate?_sound valid, externAddrsOk?_sound checked⟩
  obtain ⟨_, hp', eq⟩ := prepareDirect?_frame init
  rw [hp] at hp'
  cases hp'
  exact ⟨c, _, hc, ⟨run, rfl⟩, by rw [← eq, ← inst]⟩

variable {core : ByteArray}

private theorem engine_imports
    (he : Module.emit b ws reg pages = .ok core)
    (hw : Instantiate.coreImportsFor? (E := Root.engine) s (Module.engine b ws reg pages)
      (wires ws) f = some imports) :
    List.Forall₂ (ExternAddrOk s) imports (ws.map fun d => .func d.sig.defined) := by
  have built := Module.emit_build he
  obtain ⟨_, valid⟩ := Option.isSome_iff_exists.mp (Module.build_iff.mp built).2.2
  have typed := externAddrsOk?_sound (resolved_ok valid hw)
  rw [Module.imports_eq (Module.build_width built).1 (Wasm.Validation.validate?_sound valid)] at typed
  exact typed

theorem engine_prepare_exists (he : Module.emit b ws reg pages = .ok core)
    (hw : Instantiate.coreImportsFor? (E := Root.engine) s (Module.engine b ws reg pages)
      (wires ws) f = some imports) :
    ∃ t mi, Core3.prepareE? s (Module.engine b ws reg pages) imports = some (t, mi, none) := by
  have built := Module.emit_build he
  have typed := engine_imports he hw
  obtain ⟨_, rfl, _⟩ := word_addresses typed
  obtain ⟨_, c, _, hc, _⟩ :=
    Module.ready_exists (SingleThreaded.profile SingleThreaded.neverFail) SingleThreaded.Det.noHost built typed
  obtain ⟨_, valid⟩ := Option.isSome_iff_exists.mp (Module.build_iff.mp built).2.2
  exact fromInstantiate valid (resolved_ok valid hw) hc

theorem engine_prepare_iff {ready : Entry.Ready H}
    (he : Module.emit b ws reg pages = .ok core)
    (hw : Instantiate.coreImportsFor? (E := Root.engine) s (Module.engine b ws reg pages)
      (wires ws) f = some imports) :
    Core3.prepareE? s (Module.engine b ws reg pages) imports =
      some (ready.store, ready.instance_, none) ↔
    Entry.ReadyAfter P host ⟨s, Module.engine b ws reg pages, imports⟩ ready := by
  refine ⟨toReady, fun done => ?_⟩
  obtain ⟨_, rfl, _⟩ := word_addresses (engine_imports he hw)
  obtain ⟨u, mi, prep⟩ := engine_prepare_exists he hw
  cases Module.ready_unique (Module.emit_build he) done (toReady (ready := ⟨u, mi⟩) prep)
  exact prep

theorem engine_addresses (he : Module.emit b ws reg pages = .ok core)
    (hw : Instantiate.coreImportsFor? (E := Root.engine) s (Module.engine b ws reg pages)
      (wires ws) f = some imports) :
    imports = (ExternAddr.funcs imports).map .func := by
  obtain ⟨as, rfl, _⟩ := word_addresses (engine_imports he hw)
  have fname (xs : List Nat) : ExternAddr.funcs (xs.map .func) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ExternAddr.funcs, ih]
  rw [fname]

theorem noWords : Instantiate.coreImportsFor? (E := Root.engine) s
    (Module.engine b [] reg pages) (wires []) f = some [] := by
  have empty : Engine.Core3.importTypesE (Module.engine b [] reg pages) = [] := by
    unfold Engine.Core3.importTypesE
    split <;> rfl
  unfold Instantiate.coreImportsFor?
  rw [show Root.engine.importTypes (Module.engine b [] reg pages) = [] from empty]
  rfl

variable {dict : Words.Dictionary} {as : List Nat}

private def key (d : Words.Descriptor) : String × String × Wasm.Validation.CExternType :=
  (d.moduleName, d.exportName, .func d.sig.defined)

private theorem import_keys (he : Module.emit b ws reg pages = .ok core) :
    (Core3.importTypesE (Module.engine b ws reg pages)).map (fun p => (p.1, p.2.1, p.2.2.val)) =
      ws.map key := by
  have built := Module.emit_build he
  obtain ⟨_, valid⟩ := Option.isSome_iff_exists.mp (Module.build_iff.mp built).2.2
  rw [Core3.importTypesE_eq valid, Module.imports_eq (Module.build_width built).1
    (Wasm.Validation.validate?_sound valid)]
  show ((Words.imports ws).zip _).map _ = _
  clear he built valid
  unfold Words.imports
  generalize 0 = i
  induction ws generalizing i with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.zip_cons_cons]
    rw [ih]
    rfl

private theorem import_word {d : Words.Descriptor} {a : Nat} {ty : Root.engine.ExternType}
    (same : ty.val = .func d.sig.defined)
    (frame : ∀ p, dict d.moduleName = some p →
      (w.lookup d.moduleName).bind f.coreInstance? = some (Core3.instExports p))
    (word : Words.Resolves s dict d a) :
    Instantiate.coreImportFor? (E := Root.engine) s w f (d.moduleName, d.exportName, ty) =
      some (ExternAddr.func a) := by
  obtain ⟨p, found, named, mi, fn, wf⟩ := word
  obtain ⟨i, moduleAt, instAt⟩ := Option.bind_eq_some_iff.mp (frame _ found)
  have ok := ExternTypeOk.check_complete (TyOk.check_complete TypeCtx.ok_empty rfl) ty.property
  have typed : Core3.externTypeE? s (.func a) = some ty := by
    have ht : externAddrType? s (.func a) = some ty.val := by simp [externAddrType?, wf, same]
    simp [Core3.externTypeE?, ht, ok]
    rfl
  unfold Instantiate.coreImportFor?
  simp only [Option.bind_eq_bind, moduleAt, Option.bind_some, instAt]
  change ((Instantiate.lookupExport? (Core3.instExports p) d.exportName).bind _) = _
  rw [lookup_func named]
  change ((Core3.externTypeE? s (.func a)).bind _) = _
  rw [typed]
  change (if Root.engine.ExternSub ty ty then _ else _) = _
  rw [ite_eq_left (show Root.engine.ExternSub ty ty from .refl _ _)]
  rfl

private theorem import_words {is : List (String × String × Root.engine.ExternType)}
    (keys : is.map (fun p => (p.1, p.2.1, p.2.2.val)) = ws.map key)
    (frame : ∀ d ∈ ws, ∀ p, dict d.moduleName = some p →
      (w.lookup d.moduleName).bind f.coreInstance? = some (Core3.instExports p))
    (words : List.Forall₂ (Words.Resolves s dict) ws as) :
    is.mapM (Instantiate.coreImportFor? (E := Root.engine) s w f) = some (as.map ExternAddr.func) := by
  induction words generalizing is with
  | nil =>
    have empty : is = [] := List.map_eq_nil_iff.mp keys
    subst is
    rfl
  | @cons d a ds rest word _ ih =>
    cases is with
    | nil => cases keys
    | cons x xs =>
      rcases x with ⟨mod, name, ty⟩
      obtain ⟨first, last⟩ := List.cons.inj keys
      simp only [key, Prod.mk.injEq] at first
      obtain ⟨rfl, rfl, ht⟩ := first
      have here := import_word ht (frame _ List.mem_cons_self) word
      have next := ih last (fun _ h => frame _ (List.mem_cons_of_mem _ h))
      erw [List.mapM_cons, here, next]
      rfl

theorem resolve_words (he : Module.emit b ws reg pages = .ok core)
    (frame : ∀ d ∈ ws, ∀ p, dict d.moduleName = some p →
      ((wires ws).lookup d.moduleName).bind f.coreInstance? = some (Core3.instExports p))
    (words : Words.resolveAll? s dict ws = some as) :
    Instantiate.coreImportsFor? (E := Root.engine) s (Module.engine b ws reg pages)
      (wires ws) f = some (as.map ExternAddr.func) :=
  import_words (import_keys he) frame (Words.resolveAll?_iff.mp words)

open Silmaril.Proofs.Wasm.Component.Reference (Store.mapH)

private theorem mapWords {J : Type} (g : H → J) (h : Words.resolveAll? s dict ws = some as) :
    Words.resolveAll? (Store.mapH g s) dict ws = some as := by
  rw [Words.resolveAll?_iff] at h ⊢
  induction h with
  | nil => exact .nil
  | cons word _ ih =>
    obtain ⟨p, found, named, mi, fn, wf⟩ := word
    refine .cons ⟨p, found, named, mi, fn, ?_⟩ ih
    simp only [Store.mapH, List.getElem?_map, wf, Option.map_some]
    rfl

theorem engine_words {args : Root.Args} (d : Link ws reg (Module.engine b ws reg pages) args)
    (he : Module.emit b ws reg pages = .ok core)
    (frame : ∀ x ∈ ws, ∀ p, dict x.moduleName = some p →
      ((wires ws).lookup x.moduleName).bind d.providers.frame.coreInstance? = some (Core3.instExports p))
    (words : Words.resolveAll? d.providers.shared dict ws = some as) :
    Words.Installed d.store d.inst ws := by
  have imp := Option.some.inj (d.resolved.symm.trans (resolve_words he frame words))
  have ready : Entry.ReadyAfter (SingleThreaded.profile SingleThreaded.neverFail) SingleThreaded.Det.noHost
      ⟨Store.mapH (fun _ => 0) d.providers.shared, Module.engine b ws reg pages, d.imports⟩
      ⟨d.store, d.inst⟩ := toReady (Root.prepareE?_mapH _ d.installed)
  rw [imp] at ready
  exact (Module.ready_allocated (Module.emit_build he) ready).words (mapWords _ words)

end Silmaril.Wasm.ForthEngineComponent.Proofs
