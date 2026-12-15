module

public import Silmaril.Wasm.Execution.ForthEngine.Providers.Bytes
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Instance
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.Core.Entry.Defs
public import Silmaril.Wasm.Binary.Core.DecodeSound
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Providers.Link
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Providers.Body
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Providers.Invoke

/-! # Certified signed and unsigned Wasm dictionaries -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Providers

open Core Numerics Validation SingleThreaded SingleThreaded.Det

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H}
  {a base : Nat} {mi : ModuleInst} {sx : Signedness} {w : Word}
  {xs : List (BitVec 32)} {r : Result}

/-! ## Bytes and instantiation -/

theorem table_ok : Words.check table = .ok () := by
  simp only [table, words, Words.check, List.map_cons, List.map_nil, Words.Descriptor.key,
    String.toLower, String.map_eq_internal]
  rfl

theorem index_eq (w : Word) : table[w.index]? = some w.descriptor := by cases w <;> rfl

theorem decode_eq (sx : Signedness) : Binary.Core.decode? (bytes sx) = some (module sx) :=
  Proofs.decode_eq sx

theorem encodes (sx : Signedness) : Binary.Core.Encodes (bytes sx).data.toList (module sx) :=
  Binary.Core.decode?_sound (decode_eq sx)

theorem valid (sx : Signedness) : ModuleOk (module sx) moduleType :=
  Proofs.valid sx

/-- Append the provider to any current store. It has no imports, start or segments. -/
theorem instantiate (P : Profile) (host : HostSemantics H) (sx : Signedness) (s : Store H) :
    Instantiate P host s (module sx) [] ⟨store sx s, {module := modInst s.funcs.length}, []⟩ :=
  Proofs.instantiate P host sx s

theorem ready (P : Profile) (host : HostSemantics H) (sx : Signedness) (s : Store H) :
    Entry.ReadyAfter P host ⟨s, module sx, []⟩ ⟨store sx s, modInst s.funcs.length⟩ :=
  ⟨_, _, instantiate P host sx s, ⟨.refl, rfl⟩, rfl⟩

theorem store_ok (sx : Signedness) (hs : StoreOk s) : StoreOk (store sx s) :=
  Proofs.store_ok sx hs

theorem export_eq (base : Nat) (w : Word) :
    Game.Accept.exportFunc? (modInst base) w.descriptor.exportName = some (base + w.index) :=
  Proofs.export_eq base w

theorem installed (sx : Signedness) (s : Store H) : Installed sx (store sx s) s.funcs.length :=
  Proofs.installed sx s

/-- Other modules may be installed and change their private resources. -/
theorem installed_of_prefix (hi : Installed sx s base) (hp : s.funcs <+: t.funcs) :
    Installed sx t base :=
  Proofs.installed_of_prefix hi hp

theorem resolveAll (hi : Installed sx s base) :
    Words.resolveAll? s (dictionary base) table = some (addresses base) :=
  Proofs.resolveAll hi

/-! ## Invocation and reuse -/

/-- Well-shaped inputs always have an outcome, possibly a trap. -/
theorem accepts (sx : Signedness) (w : Word) (xs : List (BitVec 32)) :
    (∃ r, w.spec? sx xs = some r) ↔ xs.length = w.signature.inputs :=
  Proofs.accepts sx w xs

theorem result_shape (h : w.spec? sx xs = some r) :
    r = .trap ∨ ∃ ys : List (BitVec 32), r = .values (ys.map Val.i32) ∧ ys.length = w.signature.outputs :=
  Proofs.result_shape h

/-- All operands in Wasm order. The whole store survives even a trap. -/
theorem invoke_steps (hw : s.funcs[a]? = some ⟨w.signature.defined, mi, .wasm (w.func sx)⟩)
    (hr : w.spec? sx xs = some r) :
    Steps P host (invoke s a (xs.map Val.i32)) ⟨s, {}, r.toAdmin⟩ :=
  Proofs.invoke_steps hw hr

/-- Top-first Forth operands in a caller with the resolved function imports. -/
theorem call_steps {f : Frame} (hi : Installed sx s base)
    (prefix_ : addresses base <+: f.module.funcs) (hr : w.spec? sx xs.reverse = some r) :
    Steps P host ⟨s, f, vals (Words.operands xs) ++ expression (Words.callCode w.index)⟩
      ⟨s, f, r.toAdmin⟩ :=
  Proofs.call_steps hi prefix_ hr

/-- Exact result, store and frame in deterministic host-free Core execution. -/
theorem finishes_iff {o : GrowOracle} {q : Result} {final : Config H}
    (hw : s.funcs[a]? = some ⟨w.signature.defined, mi, .wasm (w.func sx)⟩)
    (hr : w.spec? sx xs = some r) :
    Entry.Finishes (profile o) noHost (invoke s a (xs.map Val.i32)) final q ↔
      final = ⟨s, {}, r.toAdmin⟩ ∧ q = r :=
  Proofs.finishes_iff hw hr

theorem not_diverges {o : GrowOracle} (hw : s.funcs[a]? = some ⟨w.signature.defined, mi, .wasm (w.func sx)⟩)
    (argc : xs.length = w.signature.inputs) :
    ¬ Diverges (profile o) noHost (invoke s a (xs.map Val.i32)) :=
  Proofs.not_diverges hw argc

end Silmaril.Wasm.Execution.ForthEngine.Providers
