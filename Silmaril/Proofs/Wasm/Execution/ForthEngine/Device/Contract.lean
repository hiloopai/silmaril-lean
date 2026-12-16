module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Execution
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.Invoke
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.State
import Silmaril.Wasm.Execution.ForthEngine.Device.Instance.Thms
import Silmaril.Wasm.Execution.ForthEngine.Words.Thms
import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
import Silmaril.Wasm.Execution.Core.Soundness
import Silmaril.Wasm.Execution.ForthEngine.Register.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Binaryen.Pass.DirectizeCast

/-! # Using both exports from a caller with disjoint memories -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Proofs

open Core Numerics SingleThreaded

variable {H : Type} {P : Profile} {host : HostSemantics H} {vm : ModuleInst}
  {n base addr : Nat} {d : State} {s t : Store H} {f g : Frame} {r : Result}

theorem live_transport (live : Live n base addr s d) (hf : s.funcs <+: t.funcs)
    (hm : t.mems[addr]? = s.mems[addr]?) : Live n base addr t d := by
  refine ⟨Device.installed_of_prefix live.installed hf, ?_⟩
  rw [hm]
  exact live.memory

theorem import_installed (live : Live n base addr s d) (hp : addresses base <+: vm.funcs) :
    Words.Installed s vm table :=
  Words.installed (resolveAll live.installed) hp (List.prefix_refl _)

theorem index_call {j : Nat} {desc : Words.Descriptor} {xs : List Cell}
    (hd : table[j]? = some desc) (hlen : xs.length = desc.sig.inputs) :
    ∃ q : Call, q.word.index = j ∧ q.word.descriptor = desc ∧ q.args = xs := by
  obtain _ | _ | j := j
  · cases hd
    obtain ⟨q, he, ha⟩ := (accepts .fetch xs).mpr hlen
    exact ⟨q, by rw [he]; rfl, by rw [he], ha⟩
  · cases hd
    obtain ⟨q, he, ha⟩ := (accepts .store xs).mpr hlen
    exact ⟨q, by rw [he]; rfl, by rw [he], ha⟩
  · simp [table, words] at hd

theorem provider_preserves (live : Live n base addr s d) (hp : addresses base <+: vm.funcs)
    (disjoint : addr ∉ vm.mems) {j a : Nat} {desc : Words.Descriptor} {xs : List Cell} {dest : Config H}
    (hd : table[j]? = some desc) (hx : vm.funcs[j]? = some a) (hlen : xs.length = desc.sig.inputs)
    (run : Entry.Finishes P host (invoke s a (xs.map Val.i32)) dest r) :
    Words.Preserves vm s dest.store ∧ ∃ d', Live n base addr dest.store d' := by
  obtain ⟨q, rfl, _, rfl⟩ := index_call hd hlen
  obtain ⟨suffix, he⟩ := hp
  have lookup : vm.funcs[q.word.index]? = some (base + q.word.index) := by
    rw [← he]
    cases q.word <;> rfl
  cases Option.some.inj (hx.symm.trans lookup)
  obtain ⟨rfl, _⟩ := (finishes_iff live q).mp run
  exact ⟨preserves q disjoint, _, post_live live q⟩

theorem invoke_ok (live : Live n base addr s d) (q : Call) :
    InvokeOk s (base + q.word.index) (q.args.map Val.i32) := by
  have hw : Words.Bound s (base + q.word.index) q.word.signature :=
    ⟨_, _, live.installed q.word⟩
  simpa only [Words.operands, List.reverse_reverse] using
    Words.invoke_ok (xs := q.args.reverse) hw (by cases q <;> rfl)

theorem post_ok (live : Live n base addr s d) (ok : StoreOk s) (q : Call) :
    StoreOk (post n addr s q) := by
  obtain ⟨_, _, _, _, _, hc⟩ := Core.invoke_ok ok (invoke_ok live q)
  obtain ⟨_, ⟨ht, _⟩, _⟩ := (Steps.safe divHost_ok hc
    (invoke_steps (P := profile neverFail) live q)).1
  exact ht

private theorem endpoint_iff (live : Live n base addr s d) (q : Call) :
    Entry.Finishes P host (q.source s base) ⟨t, {}, r.toAdmin⟩ r ↔
      t = post n addr s q ∧ r = result (step n d q).2 := by
  rw [finishes_iff live q]
  exact ⟨fun ⟨hc, hr⟩ => ⟨congrArg Config.store hc, hr⟩, fun ⟨ht, hr⟩ => ⟨by rw [ht, hr], hr⟩⟩

theorem call_iff (live : Live n base addr s d) (q : Call) {x : FuncIdx}
    (hx : f.module.funcs[x.toNat]? = some (base + q.word.index)) :
    Steps P host ⟨s, f, vals (q.args.map Val.i32) ++ [.plain (.call x)]⟩ ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ t = post n addr s q ∧ r = result (step n d q).2 := by
  refine (Entry.Invocation.call_iff hx (live.installed q.word) (Words.expand _) ?_).trans
    (and_congr_right fun _ => endpoint_iff live q)
  cases q <;> rfl

theorem callRef_iff (live : Live n base addr s d) (q : Call) {cr : Admin} (hc : cr.IsCallRef) :
    Steps P host ⟨s, f, vals (q.args.map Val.i32) ++ [.ref (.func (base + q.word.index)), cr]⟩
        ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ t = post n addr s q ∧ r = result (step n d q).2 := by
  refine (Entry.Invocation.callRef_iff hc (live.installed q.word) (Words.expand _) ?_).trans
    (and_congr_right fun _ => endpoint_iff live q)
  cases q <;> rfl

private theorem type_ok (w : Word) : Validation.TyOk {} w.signature.defined := by
  let s : Store Empty := {}
  have hs := Device.store_ok (n := 0) (s := s) (Nat.zero_le _) (by constructor <;> simp [s])
  cases hs.funcs _ (List.mem_of_getElem? (Device.installed 0 s w)) <;> assumption

theorem registered_iff (live : Live n base addr s d) (q : Call) {j count : Nat} {ty : TypeIdx}
    (reg : Register.Rep s f.module count true) (hj : j < count)
    (hx : f.module.funcs[j]? = some (base + q.word.index))
    (ht : f.module.types[ty.toNat]? = some q.word.signature.defined) :
    Steps P host ⟨s, f, vals (q.args.map Val.i32) ++ expression (Register.callCode j ty)⟩
        ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ t = post n addr s q ∧ r = result (step n d q).2 := by
  have cast := Binaryen.DirectizeCast.refOk_cast (live.installed q.word) ht (type_ok q.word)
  have force := Register.call_forced (P := P) (host := host) (f := f)
    (vs := q.args.map Val.i32) (rest := []) reg rfl hj hx cast
  rw [List.append_nil] at force
  exact (force.reaches (fun _ => Step.result_stuck r)).trans (callRef_iff live q trivial)

end Silmaril.Wasm.Execution.ForthEngine.Device.Proofs
