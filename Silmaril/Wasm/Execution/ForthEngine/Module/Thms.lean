module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Instance
public import Silmaril.Wasm.Execution.ForthEngine.Words.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Call
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Allocate
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Exists
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Imports
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Prepare

/-! # Core allocation and invocation of resident Forth functions -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module

open Core Validation Numerics

variable {H : Type} {s t : Store H} {mi : ModuleInst} {P : Profile} {host : HostSemantics H}
  {a n base : Nat} {ws : Words.Table} {b : Bodies} {x : Extra} {as : List Nat}
  {r : Result} {g : Frame} {vs : List Val}

theorem Export.idx_eq (e : Export) (hn : n + 10 ≤ 2^32) :
    (e.idx n).toNat = n + e.ordinal := Proofs.idx_eq e hn

theorem Export.typeIdx_eq (e : Export) (hn : n + 10 ≤ 2^32) :
    (e.typeIdx n).toNat = n + e.typeOffset := Proofs.typeIdx_eq e hn

theorem Export.expand (e : Export) :
    Expand e.defined (Ty.funcOf (e.params.map liftVal) [liftVal e.result]) := Proofs.expand e

theorem types_prefix (ws : Words.Table) (b : Bodies) (x : Extra) :
    ws.map (·.sig.defined) ++
        [Export.reset.defined, Export.push.defined, Export.append.defined, Export.peek.defined]
      <+: allocTypes (assemble ws b x).types := Proofs.types_prefix ws b x

theorem type_at (ws : Words.Table) (b : Bodies) (x : Extra) (hn : ws.length + 10 ≤ 2^32)
    (e : Export) :
    (allocTypes (assemble ws b x).types)[(e.typeIdx ws.length).toNat]? = some e.defined :=
  Proofs.type_at ws b x hn e

theorem func_at (ws : Words.Table) (b : Bodies) (x : Extra) (e : Export) :
    (assemble ws b x).funcs[e.ordinal]? = some (e.func ws.length b) :=
  Proofs.func_at ws b x e

/-- Connect validation to the name resolver's exact import types. -/
theorem imports_eq {mt : CModuleType}
    (hn : ws.length + 10 ≤ 2^32) (h : ModuleOk (assemble ws b x) mt) :
    mt.imports = ws.map (fun d => .func d.sig.defined) := Proofs.imports_eq hn h

/-- No validation or host assumption is required for the allocator's layout. -/
theorem allocated {refsT : List Ref} {refsE : List (List Ref)}
    (hn : ws.length + 10 ≤ 2^32) (ha : as.length = ws.length)
    (h : allocModule? s (assemble ws b x) (as.map .func) [] refsT refsE = some (t, mi)) :
    Allocated s t mi as ws b x := Proofs.allocated hn ha h

theorem allocation_exists (s : Store H) (refsT : List Ref) (refsE : List (List Ref))
    (hn : ws.length + 10 ≤ 2^32) (ha : as.length = ws.length)
    (hfn : ∀ f ∈ x.funcs, ∃ d, (allocTypes (assemble ws b x).types)[f.type.toNat]? = some d)
    (hex : ∀ e ∈ x.exports, ∃ i : FuncIdx,
      e.index = .func i ∧ i.toNat < ws.length + (10 + x.funcs.length)) :
    ∃ t mi, allocModule? s (assemble ws b x) (as.map .func) [] refsT refsE = some (t, mi) :=
  Proofs.allocation_exists s refsT refsE hn ha hfn hex

theorem Allocated.words (al : Allocated s t mi as ws b x) {dict : Words.Dictionary}
    (hr : Words.resolveAll? s dict ws = some as) : Words.Installed t mi ws :=
  Words.installed hr (by rw [al.functions]; exact List.prefix_append ..) al.prefixFuncs

theorem Allocated.memAt (al : Allocated s t mi as ws b x) :
    t.mems[s.mems.length]? = some (initialMemory x.maxPages) := by
  rw [al.mems, List.getElem?_append_right (by rfl), Nat.sub_self]
  rfl

/-- With no extensions, allocation itself completes Core preparation. -/
theorem ready_direct_iff {pages : Option Nat} {addrs : List ExternAddr} {ready : Entry.Ready H} :
    Entry.ReadyAfter P host ⟨s, assemble ws b {maxPages := pages}, addrs⟩ ready ↔
      (∃ mt, ModuleOk (assemble ws b {maxPages := pages}) mt ∧
        List.Forall₂ (ExternAddrOk s) addrs mt.imports) ∧
      allocModule? s (assemble ws b {maxPages := pages}) addrs [] [] [] =
        some (ready.store, ready.instance_) :=
  Proofs.ready_direct_iff

/-! ## Current-store entry -/

theorem Installed.of_prefix (hi : Installed s mi n base b) (keep : s.funcs <+: t.funcs) :
    Installed t mi n base b := Proofs.installed_prefix hi keep

theorem Installed.of_extend (hi : Installed s mi n base b) (he : Extend s t) :
    Installed t mi n base b := Proofs.installed_extend hi he

/-- Even an intermediate or abrupt invocation preserves the bindings under
Core's host contract. This says nothing about the contents of private memory. -/
theorem Installed.after_invoke (hi : Installed s mi n base b) (hh : HostOk host) (hs : StoreOk s)
    (ok : InvokeOk s a vs) {c : Config H} (steps : Steps P host (invoke s a vs) c) :
    StoreOk c.store ∧ Installed c.store mi n base b := Proofs.after_invoke hi hh hs ok steps

theorem Installed.invokeOk_iff (hi : Installed s mi n base b) (e : Export) :
    InvokeOk s (base + e.ordinal) vs ↔ List.Forall₂ (ValOk s) vs (e.params.map liftVal) :=
  Proofs.invokeOk_iff hi e

theorem Installed.invokeOk (hi : Installed s mi n base b) (e : Export)
    (ok : List.Forall₂ (ValOk s) vs (e.params.map liftVal)) :
    InvokeOk s (base + e.ordinal) vs := (hi.invokeOk_iff e).mpr ok

/-- Wrap an actual reduction of a Wasm body, preserving its final store for
values, traps and exceptions. Works also for extension functions. -/
theorem finishes {dt : DefType} {fn : Func} {ps rs : List CValType}
    (hf : s.funcs[a]? = some ⟨dt, mi, .wasm fn⟩)
    (he : Expand dt (Ty.funcOf ps rs)) (argc : vs.length = ps.length)
    (len : ∀ ys, r = .values ys → ys.length = rs.length)
    (body : Steps P host ⟨s, Frame.forCall mi vs fn.locals, expression fn.body⟩ ⟨t, g, r.toAdmin⟩) :
    Entry.Finishes P host (invoke s a vs) ⟨t, {}, r.toAdmin⟩ r :=
  Proofs.finishes hf he argc len body

theorem Installed.finishes (hi : Installed s mi n base b) (e : Export)
    (argc : vs.length = e.params.length) (len : ∀ ys, r = .values ys → ys.length = 1)
    (body : Steps P host ⟨s, Frame.forCall mi vs (b e).locals, expression (b e).code⟩
      ⟨t, g, r.toAdmin⟩) :
    Entry.Finishes P host (invoke s (base + e.ordinal) vs) ⟨t, {}, r.toAdmin⟩ r :=
  Module.finishes (hi.atFunc e) e.expand (by simpa using argc) len body

/-- In particular, an invocation of step can run under either loop's frame. -/
theorem Installed.call (hi : Installed s mi n base b) (e : Export) (f : Frame) (hm : f.module = mi)
    (h : Entry.Finishes P host (invoke s (base + e.ordinal) vs) ⟨t, g, r.toAdmin⟩ r) :
    Steps P host ⟨s, f, vals vs ++ [.plain (.call (e.idx n))]⟩ ⟨t, f, r.toAdmin⟩ :=
  Words.call_steps (by rw [hm, hi.index]) (hi.atFunc e) h.1

end Silmaril.Wasm.Execution.ForthEngine.Module
