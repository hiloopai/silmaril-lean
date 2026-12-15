module

public import Silmaril.Wasm.Component.ForthEngine.Installed.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Ready
import Silmaril.Proofs.Wasm.Component.ForthEngine.Engine

/-! # Linking the checked resident Forth engine -/

public section
namespace Silmaril.Wasm.ForthEngineComponent
open Component Component.Reference.DirectLift Component.Runtime Execution.Core Execution.ForthEngine
open Silmaril.Proofs.Wasm.Component.Reference (Store.mapH)

variable {b : Bounds} {ws : Words.Table} {reg : Bool} {pages : Option Nat}
  {core : ByteArray} {H : Type} {s : Store H} {f : Instantiate.Frame Root.engine}
  {imports : List ExternAddr} {args : Root.Args}

/-- A checked engine can be prepared once its imported words are resolved.
The providers need no termination or behavioral premise. -/
theorem engine_prepare_exists (he : Module.emit b ws reg pages = .ok core)
    (hw : Instantiate.coreImportsFor? (E := Root.engine) s (Module.engine b ws reg pages)
      (wires ws) f = some imports) :
    ∃ t mi, Engine.Core3.prepareE? s (Module.engine b ws reg pages) imports = some (t, mi, none) :=
  Proofs.engine_prepare_exists he hw

/-- The Component Core engine prepares exactly the instances and stores
reachable by ordinary Core instantiation. Resolution includes checking the
types of all requested words. No host call or growth decision occurs at startup. -/
theorem engine_prepare_iff {P : Numerics.Profile} {host : HostSemantics H} {ready : Entry.Ready H}
    (he : Module.emit b ws reg pages = .ok core)
    (hw : Instantiate.coreImportsFor? (E := Root.engine) s (Module.engine b ws reg pages)
      (wires ws) f = some imports) :
    Engine.Core3.prepareE? s (Module.engine b ws reg pages) imports =
      some (ready.store, ready.instance_, none) ↔
    Entry.ReadyAfter P host ⟨s, Module.engine b ws reg pages, imports⟩ ready :=
  Proofs.engine_prepare_iff he hw

/-- The link starts the Core session in a genuine ready state, after
renaming host-function tags to the type used by the session semantics. -/
theorem Link.ready {P : Numerics.Profile} {host : HostSemantics Nat}
    (d : Link ws reg (Module.engine b ws reg pages) args) :
    Entry.ReadyAfter P host
      ⟨Store.mapH (fun _ => 0) d.providers.shared, Module.engine b ws reg pages, d.imports⟩
      ⟨d.store, d.inst⟩ :=
  Proofs.toReady (Root.prepareE?_mapH _ d.installed)

/-- All resolved imports of the engine are Core function addresses. -/
theorem Link.imports_eq (d : Link ws reg (Module.engine b ws reg pages) args)
    (he : Module.emit b ws reg pages = .ok core) :
    d.imports = (ExternAddr.funcs d.imports).map .func :=
  Proofs.engine_addresses he d.resolved

/-- Initial memory, engine bodies and provider addresses in the actual
Core store used for interpreting Component calls. -/
theorem Link.allocated (d : Link ws reg (Module.engine b ws reg pages) args)
    (he : Module.emit b ws reg pages = .ok core) :
    Module.Allocated (Store.mapH (fun _ => 0) d.providers.shared) d.store d.inst
      (ExternAddr.funcs d.imports) ws (Module.bodies b ws reg) (Module.extra ws.length reg pages) := by
  have ready := d.ready (P := SingleThreaded.profile SingleThreaded.neverFail) (host := SingleThreaded.Det.noHost)
  rw [d.imports_eq he] at ready
  exact Module.ready_allocated (Module.emit_build he) ready

/-- A registered engine begins with a private table of null references. -/
theorem Link.unregistered (d : Link ws true (Module.engine b ws true pages) args)
    (he : Module.emit b ws true pages = .ok core) :
    Register.Rep d.store d.inst ws.length false := by
  have ready := d.ready (P := SingleThreaded.profile SingleThreaded.neverFail) (host := SingleThreaded.Det.noHost)
  rw [d.imports_eq he] at ready
  exact Module.ready_registered (Module.emit_build he) ready

/-- Emission checks the method indices. In registered mode the first
extension is the Core initializer with the reset signature. Thus only
Core dictionary and consumer preparation remain to be checked. -/
@[expose] def Link.ofEngine {bounds : Bounds} {ws : Words.Table} {registered : Bool}
    {maxPages : Option Nat} {core : ByteArray} {args : Root.Args} {p : Root.State}
    {imports : List ExternAddr} {shared : Store (CanonHost Root.engine)} {mi : ModuleInst}
    (he : Module.emit bounds ws registered maxPages = .ok core)
    (hp : Root.prepare? (dictionaries ws) args = some p)
    (hw : Instantiate.coreImportsFor? (E := Root.engine) p.shared
      (Module.engine bounds ws registered maxPages) (wires ws) p.frame = some imports)
    (hm : Engine.Core3.prepareE? p.shared (Module.engine bounds ws registered maxPages) imports =
      some (shared, mi, none)) :
    Link ws registered (Module.engine bounds ws registered maxPages) args :=
  Link.ofPrepare hp hw hm (by exact Proofs.engine_bound he)
    (by rintro rfl; exact ⟨rfl, _, rfl, rfl⟩)

/-- Supplying start-free provider modules and resolving the named word
imports suffice to construct a link for the checked engine. -/
theorem Link.engine_exists {p : Root.State} (he : Module.emit b ws reg pages = .ok core)
    (hp : Root.prepare? (dictionaries ws) args = some p)
    (hw : Instantiate.coreImportsFor? (E := Root.engine) p.shared
      (Module.engine b ws reg pages) (wires ws) p.frame = some imports) :
    ∃ d : Link ws reg (Module.engine b ws reg pages) args, d.providers = p ∧ d.imports = imports := by
  obtain ⟨_, _, hm⟩ := engine_prepare_exists he hw
  exact ⟨.ofEngine he hp hw hm, rfl, rfl⟩

/-- With no imported words, successful emission alone gives a link
from the empty store in either registration mode. -/
theorem Link.closed_exists (he : Module.emit b [] reg pages = .ok core) :
    ∃ d : Link [] reg (Module.engine b [] reg pages) [], d.providers = {} ∧ d.imports = [] :=
  Link.engine_exists he rfl Proofs.noWords

variable {dict : Words.Dictionary} {as : List Nat}

/-- If the instances wired into the Component expose the dictionary's exports,
Core word resolution gives exactly the imports selected by Component linking,
in descriptor order. The descriptors may name several providers. -/
theorem resolve_words (he : Module.emit b ws reg pages = .ok core)
    (frame : ∀ d ∈ ws, ∀ p, dict d.moduleName = some p →
      ((wires ws).lookup d.moduleName).bind f.coreInstance? = some (Engine.Core3.instExports p))
    (words : Words.resolveAll? s dict ws = some as) :
    Instantiate.coreImportsFor? (E := Root.engine) s (Module.engine b ws reg pages)
      (wires ws) f = some (as.map ExternAddr.func) :=
  Proofs.resolve_words he frame words

/-- Every resolved word is callable at its declared index and signature
in the initial Core store of the Component session. -/
theorem Link.words (d : Link ws reg (Module.engine b ws reg pages) args)
    (he : Module.emit b ws reg pages = .ok core)
    (frame : ∀ x ∈ ws, ∀ p, dict x.moduleName = some p →
      ((wires ws).lookup x.moduleName).bind d.providers.frame.coreInstance? = some (Engine.Core3.instExports p))
    (words : Words.resolveAll? d.providers.shared dict ws = some as) :
    Words.Installed d.store d.inst ws :=
  Proofs.engine_words d he frame words

end Silmaril.Wasm.ForthEngineComponent
