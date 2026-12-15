module

public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.Core.Instantiation
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Words.Descriptors
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Words.Link
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Words.Call

/-! # Checked word imports and execution at the current store -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Words

theorem expand (sig : Signature) :
    Validation.Expand sig.defined
      (Validation.Ty.funcOf (List.replicate sig.inputs .i32) (List.replicate sig.outputs .i32)) :=
  Proofs.expand sig

theorem allocTypes_eq (ws : Table) : Core.allocTypes (types ws) = ws.map (·.sig.defined) :=
  Proofs.allocTypes_eq ws

theorem types_length (ws : Table) : (types ws).length = ws.length :=
  Proofs.types_length ws

theorem imports_length (ws : Table) (base : Nat) : (imports ws base).length = ws.length :=
  Proofs.imports_length ws base

theorem check_ok_iff (ws : Table) (reserved : List String) (base : Nat) :
    check ws reserved base = .ok () ↔
      base + ws.length < 2 ^ 32 ∧
      (∀ d ∈ ws, d.sig.inputs < 2 ^ 32 ∧ d.sig.outputs < 2 ^ 32) ∧
      (∀ d ∈ ws, d.name ≠ "" ∧ ∀ c ∈ d.name.toList, c.isWhitespace = false) ∧
      (∀ d ∈ ws, d.key ∉ reserved.map String.toLower) ∧
      (ws.map Descriptor.key).Nodup ∧ (ws.map Descriptor.external).Nodup :=
  Proofs.check_ok_iff ws reserved base

section Indices

variable {ws : Table} {i : Nat} {d : Descriptor}

theorem types_getElem? (hd : ws[i]? = some d) :
    (types ws)[i]? = some d.sig.recType :=
  Proofs.types_getElem? hd

theorem imports_getElem? (base : Nat) (hd : ws[i]? = some d) :
    (imports ws base)[i]? = some ⟨d.moduleName, d.exportName, .func (typeIdx (base + i))⟩ :=
  Proofs.imports_getElem? base hd

theorem indices_of_check {reserved : List String} {base : Nat}
    (ok : check ws reserved base = .ok ()) (hi : i < ws.length) :
    (idx i).toNat = i ∧ (typeIdx (base + i)).toNat = base + i :=
  Proofs.indices_of_check ok hi

/-- Index by the number of defined types in the prefix, allowing recursive
groups with multiple members before or after the dictionary. -/
theorem allocTypes_getElem? (pre post : List RecType) (hd : ws[i]? = some d) :
    (Core.allocTypes (pre ++ types ws ++ post))[(Core.allocTypes pre).length + i]? =
      some d.sig.defined :=
  Proofs.allocTypes_getElem? pre post hd

end Indices

section Link

open Core

variable {H : Type} {s t : Store H} {a : Nat} {sig : Signature} {d : Descriptor}
  {ws : Table} {dict : Dictionary} {as : List Nat} {vm : ModuleInst}

theorem resolve?_iff : resolve? s dict d = some a ↔ Resolves s dict d a :=
  Proofs.resolve?_iff

theorem resolveAll?_iff : resolveAll? s dict ws = some as ↔ List.Forall₂ (Resolves s dict) ws as :=
  Proofs.resolveAll?_iff

theorem bound_prefix (h : Bound s a sig) (he : s.funcs <+: t.funcs) : Bound t a sig :=
  Proofs.bound_prefix h he

theorem installed_prefix (h : Installed s vm ws) (he : s.funcs <+: t.funcs) : Installed t vm ws :=
  Proofs.installed_prefix h he

theorem installed (hr : resolveAll? s dict ws = some as) (prefix_ : as <+: vm.funcs)
    (he : s.funcs <+: t.funcs) : Installed t vm ws :=
  Proofs.installed hr prefix_ he

theorem imports_ok (hr : resolveAll? s dict ws = some as) :
    List.Forall₂ (ExternAddrOk s) (as.map ExternAddr.func) (ws.map fun d => .func d.sig.defined) :=
  Proofs.imports_ok hr

theorem Preserves.refl (vm : ModuleInst) (s : Store H) : Preserves vm s s :=
  ⟨List.prefix_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Preserves.trans {u : Store H} (st : Preserves vm s t) (tu : Preserves vm t u) :
    Preserves vm s u :=
  ⟨st.funcs.trans tu.funcs, fun a h => (tu.mems a h).trans (st.mems a h),
    fun a h => (tu.tables a h).trans (st.tables a h)⟩

end Link

section Call

open Core Numerics Validation

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H}
  {f g : Frame} {r : Result} {a : Nat} {sig : Signature} {vs : List Val}

theorem reframe (run : Steps P host (invoke s a vs) ⟨t, g, r.toAdmin⟩) (f : Frame) :
    Steps P host ⟨s, f, (invoke s a vs).code⟩ ⟨t, f, r.toAdmin⟩ :=
  Proofs.reframe run f

theorem call_steps {i : FuncIdx} {fi : FuncInst H}
    (hx : f.module.funcs[i.toNat]? = some a) (hf : s.funcs[a]? = some fi)
    (run : Steps P host (invoke s a vs) ⟨t, g, r.toAdmin⟩) :
    Steps P host ⟨s, f, vals vs ++ [.plain (.call i)]⟩ ⟨t, f, r.toAdmin⟩ :=
  Proofs.call_steps hx hf run

theorem invoke_body {mi : ModuleInst} {fn : Func}
    (hf : s.funcs[a]? = some ⟨sig.defined, mi, .wasm fn⟩)
    (argc : vs.length = sig.inputs) (len : ∀ rs, r = .values rs → rs.length = sig.outputs)
    (body : Steps P host ⟨s, Frame.forCall mi vs fn.locals, expression fn.body⟩
      ⟨t, g, r.toAdmin⟩) : Steps P host (invoke s a vs) ⟨t, {}, r.toAdmin⟩ :=
  Proofs.invoke_body hf argc len body

theorem invoke_ok {xs : List (BitVec 32)} (hw : Bound s a sig) (argc : xs.length = sig.inputs) :
    InvokeOk s a (operands xs) :=
  Proofs.invoke_ok hw argc

end Call

end Silmaril.Wasm.Execution.ForthEngine.Words
