module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Defs
public import Silmaril.Wasm.Execution.Core.Entry.Invocation.Defs
import Silmaril.Wasm.Execution.ForthEngine.Register.Invocation.Thms
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Thms

/-! Resolving either emitted call instruction to the same Core invocation. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Proofs

open Core Numerics Validation

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {sig : Words.Signature} {im : Image} {n i a : Nat} {registered : Bool}

theorem call_seq_iff {rest : List Admin} {dest : Config H}
    (hx : f.module.funcs[i]? = some a) (bound : Words.Bound s a sig)
    (hi : i < n) (hn : n < 2 ^ 32)
    (reg : registered = true → Register.Rep s f.module n true ∧ f.module.types[i]? = some sig.defined)
    (done : Entry.Invocation.PastCall dest.code) (quiet : ∀ z, ¬Core.Step P host dest z) :
    Steps P host ⟨s, f, vals (args im sig) ++ expression (call registered i) ++ rest⟩ dest ↔
      ∃ u raw, Returns P host s im a sig u raw ∧
        Steps P host ⟨u, f, raw.toAdmin ++ rest⟩ dest := by
  have argc : (args im sig).length = sig.inputs := by simp [args, Words.operands]
  cases registered
  · obtain ⟨mi, fn, hf⟩ := bound
    have he : (Words.idx i).toNat = i := Nat.mod_eq_of_lt (hi.trans hn)
    have ha : f.module.funcs[(Words.idx i).toNat]? = some a := by rwa [he]
    rw [List.append_assoc]
    exact Entry.Invocation.call_seq_iff (ws := []) (args := args im sig) ha hf (Words.expand sig)
      (by simp only [Ty.length_ofList, List.length_replicate, argc]) done
  · obtain ⟨ready, ht⟩ := reg rfl
    have he : (Words.typeIdx i).toNat = i := Nat.mod_eq_of_lt (hi.trans hn)
    exact Register.call_seq_iff (vs := []) (ty := Words.typeIdx i) ready rfl hi hx bound
      (by rwa [he]) argc quiet done

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Proofs
