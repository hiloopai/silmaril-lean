module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Prepared
public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Requests
public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Ready
import Silmaril.Wasm.Execution.ForthEngine.Register.Assembly.Thms

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Proofs

open Core Numerics SingleThreaded
variable {H : Type} {s : Store H} {as : List Nat} {dict : Words.Dictionary}
  {b : Bounds} {ws : Words.Table} {reg : Bool} {pages : Option Nat} {m : Wasm.Module}
  {P : Profile} {host : HostSemantics H} {ready : Entry.Ready H} {bs : ByteArray}

private theorem exported_names {mi : ModuleInst} {es : List Wasm.Export} {xs : List ExportInst}
    (h : es.mapM (allocExport? mi) = some xs) : xs.map ExportInst.name = es.map Wasm.Export.name := by
  induction es generalizing xs with
  | nil => cases h; rfl
  | cons e es ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, tail, ht, eq⟩ := h
    cases eq
    unfold allocExport? at hx
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp [ih ht]

private theorem names {mi : ModuleInst}
    (ex : (Module.engine b ws reg pages).exports.mapM (allocExport? mi) = some mi.exports) :
    Names mi := by
  intro name a lookup
  obtain ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp lookup
  have found : x.name = name := by simpa using List.find?_some hx
  have mem : name ∈ mi.exports.map ExportInst.name :=
    List.mem_map.mpr ⟨x, List.mem_of_find?_eq_some hx, found⟩
  rw [exported_names ex] at mem
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
  rcases List.mem_append.mp he with regular | extra
  · obtain ⟨op, _, rfl⟩ := List.mem_map.mp regular
    exact .inr ⟨op, rfl⟩
  · cases reg with
    | false => cases extra
    | true => cases List.mem_singleton.mp extra; exact .inl rfl

theorem prepared (hb : Module.build b ws reg pages = .ok m)
    (words : Words.resolveAll? s dict ws = some as)
    (h : Loaded P host ⟨s, m, as.map .func⟩ ready) : Prepared b ws reg pages s as ready := by
  have al := Module.ready_allocated hb h.initialized
  have bind : Initializer ready.instance_ ws.length s.funcs.length reg ready.store := by
    cases reg with
    | false => exact Register.no_initializer al rfl
    | true =>
      exact Register.initializer_bound al (Words.resolveAll?_iff.mp words).length_eq.symm
        ((Module.build_width hb).2 rfl) rfl rfl
  have cfg := Module.checkConfig_iff.mp (Module.build_iff.mp hb).1
  refine ⟨cfg.1, (Module.build_width hb).1, cfg.2.1.2, al,
    ⟨⟨al.installed, h.after⟩, names al.exports, bind⟩, al.words words, ?_, ?_,
    Module.initial_rep pages⟩
  · rintro rfl
    exact Module.ready_registered hb h.initialized
  · cases reg <;> exact al.memAt

/-- Both modes have a canonical startup independent of the execution
profile and host. In particular, no host progress premise is needed. -/
theorem loaded_change {P' : Profile} {host' : HostSemantics H}
    (hb : Module.build b ws reg pages = .ok m) (h : Loaded P host ⟨s, m, as.map .func⟩ ready) :
    Loaded P' host' ⟨s, m, as.map .func⟩ ready := by
  refine ⟨h.before, h.valid, ?_, h.after⟩
  have hr := h.initialized
  rw [(Module.build_iff.mp hb).2.1] at hr ⊢
  cases reg with
  | false => exact Module.ready_direct_iff.mpr (Module.ready_direct_iff.mp hr)
  | true =>
    have shape := Module.registered_shape b ws pages
    exact (Register.readyAfter_iff shape).mpr ((Register.readyAfter_iff shape).mp hr)

theorem emitted (P : Profile) (host : HostSemantics H) (hs : StoreOk s)
    (emit : Module.emit b ws reg pages = .ok bs) (words : Words.resolveAll? s dict ws = some as) :
    Binary.Core.decode? bs = some (Module.engine b ws reg pages) ∧ ∃ ready,
      Loaded P host ⟨s, Module.engine b ws reg pages, as.map .func⟩ ready ∧
        Prepared b ws reg pages s as ready := by
  have hb := Module.emit_build emit
  obtain ⟨_, h, _⟩ := Module.loaded_exists P divHost_ok hs hb words
  exact ⟨Module.emit_decode emit, _, loaded_change hb h, prepared hb words h⟩

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Proofs
