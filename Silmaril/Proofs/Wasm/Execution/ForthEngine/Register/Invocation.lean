module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Words.Thms
public import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Signature

/-! # Finite executions of a provider call in the current store -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Proofs

open Core Core.Entry Validation

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {s t : Store H} {mi : ModuleInst} {f g : Frame} {dest : Config H} {r : Result}
  {n i a : Nat} {ty : TypeIdx} {sig : Words.Signature} {vs args : List Val} {rest : List Admin}

private theorem argc (len : args.length = sig.inputs) :
    args.length = (Ty.ofList (List.replicate sig.inputs Ty.i32)).length := by
  rw [Ty.length_ofList, List.length_replicate, len]

theorem call_seq (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n)
    (ha : mi.funcs[i]? = some a) (bound : Words.Bound s a sig)
    (typeAt : mi.types[ty.toNat]? = some sig.defined) (hn : args.length = sig.inputs)
    (run : Finishes P host (invoke s a args) dest r) :
    Steps P host ⟨s, f, vals (vs ++ args) ++ expression (callCode i ty) ++ rest⟩
      ⟨dest.store, f, vals vs ++ r.toAdmin ++ rest⟩ := by
  have cast := (cast_iff bound typeAt).mpr rfl
  obtain ⟨_, _, fn⟩ := bound
  exact (Register.call_forced h hf hi ha cast).steps.trans
    (Invocation.callRef_seq (cr := .plain (.callRef ty)) trivial fn (Words.expand sig) (argc hn) run)

theorem call_seq_iff (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n)
    (ha : mi.funcs[i]? = some a) (bound : Words.Bound s a sig)
    (typeAt : mi.types[ty.toNat]? = some sig.defined) (hn : args.length = sig.inputs)
    (quiet : ∀ z, ¬ Step P host dest z) (done : Invocation.PastCall dest.code) :
    Steps P host ⟨s, f, vals (vs ++ args) ++ expression (callCode i ty) ++ rest⟩ dest ↔
      ∃ (u : Store H) (o : Result), Finishes P host (invoke s a args) ⟨u, {}, o.toAdmin⟩ o ∧
        Steps P host ⟨u, f, vals vs ++ o.toAdmin ++ rest⟩ dest := by
  have cast := (cast_iff bound typeAt).mpr rfl
  obtain ⟨_, _, fn⟩ := bound
  exact ((Register.call_forced h hf hi ha cast).reaches quiet).trans
    (Invocation.callRef_seq_iff (cr := .plain (.callRef ty)) trivial fn (Words.expand sig) (argc hn) done)

theorem call_iff (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n)
    (ha : mi.funcs[i]? = some a) (bound : Words.Bound s a sig)
    (typeAt : mi.types[ty.toNat]? = some sig.defined) (hn : args.length = sig.inputs) :
    Steps P host ⟨s, f, vals args ++ expression (callCode i ty)⟩ ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r := by
  have cast := (cast_iff bound typeAt).mpr rfl
  obtain ⟨_, _, fn⟩ := bound
  have start := Register.call_forced (P := P) (host := host) (vs := args) (rest := []) h hf hi ha cast
  rw [List.append_nil] at start
  exact (start.reaches (fun _ => Step.result_stuck r)).trans
    (Invocation.callRef_iff (cr := .plain (.callRef ty)) trivial fn (Words.expand sig) (argc hn))

theorem indirect_iff_direct (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n)
    (ha : mi.funcs[i]? = some a) (bound : Words.Bound s a sig)
    (typeAt : mi.types[ty.toNat]? = some sig.defined) (hn : args.length = sig.inputs)
    (quiet : ∀ z, ¬ Step P host dest z) (done : Invocation.PastCall dest.code) :
    Steps P host ⟨s, f, vals (vs ++ args) ++ expression (callCode i ty) ++ rest⟩ dest ↔
      Steps P host ⟨s, f, vals (vs ++ args) ++ expression (Words.callCode i) ++ rest⟩ dest := by
  rw [call_seq_iff h hf hi ha bound typeAt hn quiet done]
  have num : (Words.idx i).toNat = i := Nat.mod_eq_of_lt (hi.trans h.fits)
  have hx : f.module.funcs[(Words.idx i).toNat]? = some a := by rw [hf, num, ha]
  obtain ⟨_, _, fn⟩ := bound
  rw [List.append_assoc (vals (vs ++ args))]
  exact (Invocation.call_seq_iff hx fn (Words.expand sig) (argc hn) done).symm

theorem trap_iff {c : Config H} (h : ∃ suffix, Forced P host c ⟨s, f, vals vs ++ .trap :: suffix⟩)
    (quiet : ∀ z, ¬ Step P host dest z) : Steps P host c dest ↔ dest = ⟨s, f, [.trap]⟩ := by
  obtain ⟨suffix, run⟩ := h
  rw [run.reaches quiet]
  have trap := Invocation.continuation_iff (ws := vs) (rest := suffix) (r := .trap) (t := s) (f := f) quiet
  rw [List.append_assoc] at trap
  exact trap

end Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
