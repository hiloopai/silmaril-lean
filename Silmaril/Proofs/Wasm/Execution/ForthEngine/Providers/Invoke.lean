module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Providers.Link
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.SingleThreaded.Exec.InvokeRun
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Providers.Body
import Silmaril.Wasm.Execution.ForthEngine.Words.Thms
import Silmaril.Wasm.Execution.Core.Entry.Thms
import Silmaril.Wasm.Execution.Core.Intrinsic.Normalize.Thms
import Silmaril.Wasm.Behaviour.Refinement.Interpreter

/-! From validated providers to current-store Core calls. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Providers.Proofs

open Core Numerics SingleThreaded SingleThreaded.Det

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H}
  {a base : Nat} {mi : ModuleInst} {sx : Signedness} {w : Word}
  {xs : List (BitVec 32)} {r : Result}

theorem store_ok (sx : Signedness) (hs : StoreOk s) : StoreOk (store sx s) := by
  obtain ⟨_, ⟨ht, _⟩, _⟩ :=
    Instantiate.ok divHost_ok hs (instantiate (profile neverFail) divHost sx s)
  exact ht

theorem resolveAll (hi : Installed sx s base) :
    Words.resolveAll? s (dictionary base) table = some (addresses base) := by
  have bind (w : Word) : Words.Resolves s (dictionary base) w.descriptor (base + w.index) :=
    ⟨modInst base, by cases w <;> rfl, export_eq base w, modInst base, w.func sx, hi w⟩
  exact Words.resolveAll?_iff.mpr
    (.cons (bind .limit) (.cons (bind .assert) (.cons (bind .divmod) (.cons (bind .quot) .nil))))

theorem invoke_steps (hw : s.funcs[a]? = some ⟨w.signature.defined, mi, .wasm (w.func sx)⟩)
    (hr : w.spec? sx xs = some r) :
    Steps P host (invoke s a (xs.map Val.i32)) ⟨s, {}, r.toAdmin⟩ := by
  have args := (accepts sx w xs).mp ⟨r, hr⟩
  have len (vs : List Val) (hv : r = .values vs) : vs.length = w.signature.outputs := by
    rcases result_shape hr with ht | ⟨ys, he, hlen⟩
    · simp [ht] at hv
    · cases Result.values.inj (hv.symm.trans he)
      simpa only [List.length_map] using hlen
  exact Words.invoke_body hw (by simpa only [List.length_map] using args) len (body_steps hr)

theorem call_steps {f : Frame} (hi : Installed sx s base)
    (prefix_ : addresses base <+: f.module.funcs) (hr : w.spec? sx xs.reverse = some r) :
    Steps P host ⟨s, f, vals (Words.operands xs) ++ expression (Words.callCode w.index)⟩
      ⟨s, f, r.toAdmin⟩ := by
  obtain ⟨tail, htail⟩ := prefix_
  have lookup : f.module.funcs[(Words.idx w.index).toNat]? = some (base + w.index) := by
    rw [← htail]
    cases w <;> rfl
  exact Words.call_steps lookup (hi w) (invoke_steps (hi w) hr)

theorem finishes_iff {o : GrowOracle} {q : Result} {final : Config H}
    (hw : s.funcs[a]? = some ⟨w.signature.defined, mi, .wasm (w.func sx)⟩)
    (hr : w.spec? sx xs = some r) :
    Entry.Finishes (profile o) noHost (invoke s a (xs.map Val.i32)) final q ↔
      final = ⟨s, {}, r.toAdmin⟩ ∧ q = r := by
  have run : Entry.Finishes (profile o) noHost (invoke s a (xs.map Val.i32))
      ⟨s, {}, r.toAdmin⟩ r := ⟨invoke_steps hw hr, rfl⟩
  exact ⟨fun other => Entry.finishes_unique other run, fun ⟨hd, hq⟩ => hd ▸ hq ▸ run⟩

theorem not_diverges {o : GrowOracle} (hw : s.funcs[a]? = some ⟨w.signature.defined, mi, .wasm (w.func sx)⟩)
    (argc : xs.length = w.signature.inputs) :
    ¬ Diverges (profile o) noHost (invoke s a (xs.map Val.i32)) := by
  obtain ⟨r, hr⟩ := (accepts sx w xs).mpr argc
  exact Intrinsic.noHost_not_diverges_of_normal_form (invoke_steps hw hr)
    (fun _ => Exec.BehaviourRefinement.not_step_of_terminal ⟨r, rfl⟩)

end Silmaril.Wasm.Execution.ForthEngine.Providers.Proofs
