module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Words.Thms
public import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
import Silmaril.Wasm.Abstract.HostCall.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Signature
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Invocation

/-! # Exact Core invocation semantics of registered Forth words -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register

open Core Core.Entry

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {s t : Store H} {mi : ModuleInst} {f g : Frame} {dest : Config H} {r : Result}
  {n i a : Nat} {b : Bool} {ty : TypeIdx} {sig expected : Words.Signature}
  {vs args : List Val} {rest : List Admin}

/-- For all-i32 word signatures the Wasm reference cast succeeds exactly
when the input counts and the output counts match. -/
theorem cast_iff (bound : Words.Bound s a sig) (typeAt : mi.types[ty.toNat]? = some expected.defined) :
    RefOk s (.func a) (mi.instRef ⟨true, .typeIdx ty⟩) ↔ sig = expected :=
  Proofs.cast_iff bound typeAt

theorem Rep.of_preserves (h : Rep s mi n b) (keep : Words.Preserves mi s t) : Rep t mi n b :=
  Proofs.preserves h keep

/-- Each finite invocation can be replayed at the indirect call site. -/
theorem call_seq (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n)
    (ha : mi.funcs[i]? = some a) (bound : Words.Bound s a sig)
    (typeAt : mi.types[ty.toNat]? = some sig.defined) (hn : args.length = sig.inputs)
    (run : Finishes P host (invoke s a args) dest r) :
    Steps P host ⟨s, f, vals (vs ++ args) ++ expression (callCode i ty) ++ rest⟩
      ⟨dest.store, f, vals vs ++ r.toAdmin ++ rest⟩ :=
  Proofs.call_seq h hf hi ha bound typeAt hn run

/-- Reflect and replay an invocation in its continuation, including the
callee store on traps and throws. A stuck callee frame is excluded. -/
theorem call_seq_iff (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n)
    (ha : mi.funcs[i]? = some a) (bound : Words.Bound s a sig)
    (typeAt : mi.types[ty.toNat]? = some sig.defined) (hn : args.length = sig.inputs)
    (quiet : ∀ z, ¬ Step P host dest z) (done : Invocation.PastCall dest.code) :
    Steps P host ⟨s, f, vals (vs ++ args) ++ expression (callCode i ty) ++ rest⟩ dest ↔
      ∃ (u : Store H) (o : Result), Finishes P host (invoke s a args) ⟨u, {}, o.toAdmin⟩ o ∧
        Steps P host ⟨u, f, vals vs ++ o.toAdmin ++ rest⟩ dest :=
  Proofs.call_seq_iff h hf hi ha bound typeAt hn quiet done

/-- Label exits cover results, branches, returns, and tail transfers. -/
theorem call_exit_iff (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n)
    (ha : mi.funcs[i]? = some a) (bound : Words.Bound s a sig)
    (typeAt : mi.types[ty.toNat]? = some sig.defined) (hn : args.length = sig.inputs)
    {arity : Nat} {cont : Expr} {out : List Admin} (exit : LabelExit arity cont dest.code out) :
    Steps P host ⟨s, f, vals (vs ++ args) ++ expression (callCode i ty) ++ rest⟩ dest ↔
      ∃ (u : Store H) (o : Result), Finishes P host (invoke s a args) ⟨u, {}, o.toAdmin⟩ o ∧
        Steps P host ⟨u, f, vals vs ++ o.toAdmin ++ rest⟩ dest :=
  call_seq_iff h hf hi ha bound typeAt hn (Abstract.labelExit_stuck exit) (Invocation.pastCall_exit exit)

/-- A call on its arguments alone restores the caller frame. -/
theorem call_iff (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n)
    (ha : mi.funcs[i]? = some a) (bound : Words.Bound s a sig)
    (typeAt : mi.types[ty.toNat]? = some sig.defined) (hn : args.length = sig.inputs) :
    Steps P host ⟨s, f, vals args ++ expression (callCode i ty)⟩ ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r :=
  Proofs.call_iff h hf hi ha bound typeAt hn

/-- On a registered slot, replacing direct dispatch by indirect dispatch
preserves and reflects finite exits in any continuation. -/
theorem indirect_iff_direct (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n)
    (ha : mi.funcs[i]? = some a) (bound : Words.Bound s a sig)
    (typeAt : mi.types[ty.toNat]? = some sig.defined) (hn : args.length = sig.inputs)
    (quiet : ∀ z, ¬ Step P host dest z) (done : Invocation.PastCall dest.code) :
    Steps P host ⟨s, f, vals (vs ++ args) ++ expression (callCode i ty) ++ rest⟩ dest ↔
      Steps P host ⟨s, f, vals (vs ++ args) ++ expression (Words.callCode i) ++ rest⟩ dest :=
  Proofs.indirect_iff_direct h hf hi ha bound typeAt hn quiet done

/-! ## Raw calls that cannot enter the provider -/

theorem null_iff (h : Rep s mi n false) (hf : f.module = mi) (hi : i < n)
    (quiet : ∀ z, ¬ Step P host dest z) :
    Steps P host ⟨s, f, vals vs ++ expression (callCode i ty) ++ rest⟩ dest ↔
      dest = ⟨s, f, [.trap]⟩ :=
  Proofs.trap_iff (null_forced h hf hi) quiet

theorem outOfBounds_iff (h : Rep s mi n b) (hf : f.module = mi) (hi : n ≤ i) (fits : i < 2 ^ 32)
    (quiet : ∀ z, ¬ Step P host dest z) :
    Steps P host ⟨s, f, vals vs ++ expression (callCode i ty) ++ rest⟩ dest ↔
      dest = ⟨s, f, [.trap]⟩ :=
  Proofs.trap_iff (outOfBounds_forced h hf hi fits) quiet

theorem mismatch_iff (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n)
    (ha : mi.funcs[i]? = some a) (bound : Words.Bound s a sig)
    (typeAt : mi.types[ty.toNat]? = some expected.defined) (bad : sig ≠ expected)
    (quiet : ∀ z, ¬ Step P host dest z) :
    Steps P host ⟨s, f, vals vs ++ expression (callCode i ty) ++ rest⟩ dest ↔
      dest = ⟨s, f, [.trap]⟩ :=
  Proofs.trap_iff ⟨_, mismatch_forced h hf hi ha (mt (cast_iff bound typeAt).mp bad)⟩ quiet

end Silmaril.Wasm.Execution.ForthEngine.Register
