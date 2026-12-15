module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Prepare.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Entry.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Module.Thms

/-! # Connecting registration to Core module assembly -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Proofs

open Core

variable {H : Type} {s t : Store H} {mi : ModuleInst} {as : List Nat} {ws : Words.Table}
  {b : Module.Bodies} {x : Module.Extra}

theorem assembled_shape (tabs : x.tables = [table ws.length]) (elems : x.elems = [declarations ws.length]) :
    Shape (Module.assemble ws b x) ws.length := by
  refine ⟨Words.imports_length ws 0, ?_, tabs, elems, rfl, rfl, rfl⟩
  intro im him
  obtain ⟨⟨_, i⟩, _, rfl⟩ := List.mem_map.mp him
  exact ⟨Words.typeIdx i, rfl⟩

private theorem find_initializer (al : Module.Allocated s t mi as ws b x) {extras : List ExportInst}
    (more : x.exports.mapM (allocExport? mi) = some extras) :
    mi.exports.find? (·.name = "initialize") = extras.find? (·.name = "initialize") := by
  have exports := al.exports
  simp only [Module.assemble, Module.Export.all, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mapM_cons, Module.Export.decl, allocExport?, al.installed.index, more,
    Option.map_some, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at exports
  rw [← exports]
  rfl

theorem no_initializer (al : Module.Allocated s t mi as ws b x) (ex : x.exports = []) :
    Game.Accept.exportFunc? mi "initialize" = none := by
  unfold Game.Accept.exportFunc?
  rw [find_initializer al (extras := []) (by rw [ex]; rfl)]
  rfl

theorem initializer_bound (al : Module.Allocated s t mi as ws b x)
    (ha : as.length = ws.length) (fits : ws.length + 10 < 2 ^ 32)
    (fn : x.funcs = [Register.initialize ws.length (Module.Export.reset.typeIdx ws.length)])
    (ex : x.exports = [⟨"initialize", .func (Words.idx (ws.length + 10))⟩]) :
    Game.Accept.exportFunc? mi "initialize" = some (s.funcs.length + 10) ∧
      t.funcs[s.funcs.length + 10]? = some ⟨Module.Export.reset.defined, mi,
        .wasm (Register.initialize ws.length (Module.Export.reset.typeIdx ws.length))⟩ := by
  have index : (Words.idx (ws.length + 10)).toNat = ws.length + 10 := Nat.mod_eq_of_lt fits
  have addr : mi.funcs[(Words.idx (ws.length + 10)).toNat]? = some (s.funcs.length + 10) := by
    rw [index, al.functions, fn, List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left]
    rfl
  constructor
  · have more : x.exports.mapM (allocExport? mi) =
        some [⟨"initialize", .func (s.funcs.length + 10)⟩] := by
      simp [ex, allocExport?, addr]
    unfold Game.Accept.exportFunc?
    rw [find_initializer al more]
    rfl
  · refine al.localAt ?_ (al.installed.typeAt .reset)
    rw [Module.assemble, fn]
    rfl

theorem ready_initialize_iff {P : Numerics.Profile} {host : HostSemantics H}
    {v : Entry.Ready H} {reply : Session.Reply} (fits : ws.length + 10 < 2 ^ 32)
    (fn : x.funcs = [Register.initialize ws.length (Module.Export.reset.typeIdx ws.length)])
    (ex : x.exports = [⟨"initialize", .func (Words.idx (ws.length + 10))⟩])
    (tabs : x.tables = [table ws.length]) (elems : x.elems = [declarations ws.length])
    (load : Entry.ReadyAfter P host ⟨s, Module.assemble ws b x, as.map .func⟩ v) :
    Session.Call P host v.instance_ v.store ⟨"initialize", []⟩ t reply ↔
      t = installed v.store v.instance_ ws.length ∧ reply = .done (.values [.i32 0]) := by
  have shape := assembled_shape (b := b) tabs elems
  have fresh := (readyAfter shape load).1
  obtain ⟨⟨_, xtI, valid, actual⟩, _, allocStore, alloc, store⟩ := (readyAfter_iff shape).mp load
  have same : xtI = ws.map (fun d => .func d.sig.defined) := Module.imports_eq fits.le valid
  have ha : as.length = ws.length := by
    simpa only [same, List.length_map] using actual.length_eq
  obtain ⟨name, binding⟩ := initializer_bound (Module.allocated fits.le ha alloc) ha fits fn ex
  have hf : v.store.funcs = allocStore.funcs := by rw [store]; rfl
  rw [← hf] at binding
  exact initialize_call_iff fresh binding (Module.Export.expand .reset) name

end Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
