module

public import Silmaril.Wasm.Execution.Core.Entry.Invocation.Defs
public import Silmaril.Wasm.Execution.Core.Entry.Defs
public import Silmaril.Wasm.Abstract.HostCall.Defs
public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Thms
import Silmaril.Proofs.Wasm.Execution.Core.Entry.Invocation.Split
import Silmaril.Proofs.Wasm.Execution.Core.Entry.Invocation.Body

/-! # Finite calls with an arbitrary Core profile and host -/

public section
namespace Silmaril.Wasm.Execution.Core.Entry.Invocation

open Numerics Validation Abstract

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {s t : Store H} {f : Frame} {a : Nat} {fi : FuncInst H} {x : FuncIdx}
  {ps rs : Ty (.list .val)} {ws args : List Val} {cr : Admin} {rest : List Admin}
  {N : Nat} {dest : Config H} {r : Result}

@[simp] theorem pastCall_vals (vs : List Val) (rest : List Admin) :
    PastCall (vals vs ++ rest) ↔ PastCall rest :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.pastCall_vals vs rest

@[simp] theorem pastCall_result (r : Result) : PastCall r.toAdmin :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.pastCall_result r

/-- Every input form of a Core label exit qualifies, including tail transfers. -/
theorem pastCall_exit {n : Nat} {cont : Expr} {b out : List Admin}
    (h : LabelExit n cont b out) : PastCall b :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.pastCall_exit h

@[simp] theorem pastCall_br (l : LabelIdx) (rest : List Admin) :
    PastCall (.plain (.br l) :: rest) := ⟨id, trivial⟩

@[simp] theorem pastCall_return (rest : List Admin) :
    PastCall (.plain .return_ :: rest) := ⟨id, trivial⟩

/-- A completed invocation restores the empty caller frame. Replay this
same result, including the post-call store, under any frame and call annotation. -/
theorem invoke_replay (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (run : Entry.Finishes P host (invoke s a args) dest r) :
    dest.frame = {} ∧ ∀ (g : Frame) (d : Admin), d.IsCallRef →
      Steps P host ⟨s, g, vals args ++ [.ref (.func a), d]⟩ ⟨dest.store, g, r.toAdmin⟩ :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.invoke_replay hf he hn run

/-- A direct call on exactly its arguments restores its caller and has the
same finite outcomes as an invocation. Arguments are in declaration order. -/
theorem call_iff (hx : f.module.funcs[x.toNat]? = some a) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length) {g : Frame} :
    Steps P host ⟨s, f, vals args ++ [.plain (.call x)]⟩ ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.call_iff hx hf he hn

/-- Resolved function reference, after any table lookup and cast. -/
theorem callRef_iff (hc : cr.IsCallRef) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length) {g : Frame} :
    Steps P host ⟨s, f, vals args ++ [.ref (.func a), cr]⟩ ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.callRef_iff hc hf he hn

/-- Insert a particular invocation into a direct call site. -/
theorem call_seq (hx : f.module.funcs[x.toNat]? = some a) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (run : Entry.Finishes P host (invoke s a args) dest r) :
    Steps P host ⟨s, f, vals (ws ++ args) ++ .plain (.call x) :: rest⟩
      ⟨dest.store, f, vals ws ++ r.toAdmin ++ rest⟩ :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.call_seq hx hf he hn run

/-- Insert a particular invocation into a resolved reference call site. -/
theorem callRef_seq (hc : cr.IsCallRef) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (run : Entry.Finishes P host (invoke s a args) dest r) :
    Steps P host ⟨s, f, vals (ws ++ args) ++ .ref (.func a) :: cr :: rest⟩
      ⟨dest.store, f, vals ws ++ r.toAdmin ++ rest⟩ :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.callRef_seq hc hf he hn run

/-- Split a finite run, or compose it from a real invocation and continuation. -/
theorem call_seq_iff (hx : f.module.funcs[x.toNat]? = some a) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (done : PastCall dest.code) :
    Steps P host ⟨s, f, vals (ws ++ args) ++ .plain (.call x) :: rest⟩ dest ↔
      ∃ (t : Store H) (r : Result), Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r ∧
        Steps P host ⟨t, f, vals ws ++ r.toAdmin ++ rest⟩ dest :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.call_seq_iff hx hf he hn done

/-- Split or compose a resolved reference call, including tail calls in the callee. -/
theorem callRef_seq_iff (hc : cr.IsCallRef) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (done : PastCall dest.code) :
    Steps P host ⟨s, f, vals (ws ++ args) ++ .ref (.func a) :: cr :: rest⟩ dest ↔
      ∃ (t : Store H) (r : Result), Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r ∧
        Steps P host ⟨t, f, vals ws ++ r.toAdmin ++ rest⟩ dest :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.callRef_seq_iff hc hf he hn done

/-- The continuation is strictly shorter, for induction on finite loop runs. -/
theorem call_stepsN (hx : f.module.funcs[x.toNat]? = some a) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (done : PastCall dest.code)
    (run : StepsN P host N ⟨s, f, vals (ws ++ args) ++ .plain (.call x) :: rest⟩ dest) :
    ∃ (t : Store H) (r : Result) (k : Nat), k < N ∧
      Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r ∧
      StepsN P host k ⟨t, f, vals ws ++ r.toAdmin ++ rest⟩ dest :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.call_stepsN hx hf he hn done run

/-- Counted reflection at a resolved reference call. -/
theorem callRef_stepsN (hc : cr.IsCallRef) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (done : PastCall dest.code)
    (run : StepsN P host N ⟨s, f, vals (ws ++ args) ++ .ref (.func a) :: cr :: rest⟩ dest) :
    ∃ (t : Store H) (r : Result) (k : Nat), k < N ∧
      Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r ∧
      StepsN P host k ⟨t, f, vals ws ++ r.toAdmin ++ rest⟩ dest :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.callRef_stepsN hc hf he hn done run

/-- At a terminal observation, traps and throws discard the prefix and
continuation. The store at the callee result is preserved in both cases. -/
theorem continuation_iff (end_ : ∀ c, ¬ Step P host dest c) :
    Steps P host ⟨t, f, vals ws ++ r.toAdmin ++ rest⟩ dest ↔
      match r with
      | .values vs => Steps P host ⟨t, f, vals (ws ++ vs) ++ rest⟩ dest
      | .trap => dest = ⟨t, f, [.trap]⟩
      | .throw addr => dest = ⟨t, f, throwing addr⟩ :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.continuation_iff end_

/-! ## Installed Wasm bodies -/

variable {fn : Func}

/-- Follow the real function label and frame. The final run also follows any
tail transfer. The callee uses its own module and declared locals. -/
theorem invoke_body_iff (hf : s.funcs[a]? = some fi) (hc : fi.code = .wasm fn)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length) :
    Entry.Finishes P host (invoke s a args) dest r ↔
      ∃ (c : Config H) (mid out : List Admin),
        Steps P host ⟨s, Frame.forCall fi.module args fn.locals, expression fn.body⟩ c ∧
        LabelExit rs.length [] c.code mid ∧ FrameExit c.store c.frame rs.length mid out ∧
        Entry.Finishes P host ⟨c.store, {}, out⟩ dest r :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.invoke_body_iff hf hc he hn

/-- Lift a particular body result to entry. Other exits are unrestricted. -/
theorem invoke_of_body (hf : s.funcs[a]? = some fi) (hc : fi.code = .wasm fn)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (arity : ∀ vs, r = .values vs → vs.length = rs.length) {g : Frame}
    (body : Steps P host ⟨s, Frame.forCall fi.module args fn.locals, expression fn.body⟩
      ⟨t, g, r.toAdmin⟩) :
    Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.invoke_of_body hf hc he hn arity body

/-- If all reachable exits through the function label are results, the exact
invocation outcomes are the right-arity body results. The caller frame is empty. -/
theorem invoke_result_iff (hf : s.funcs[a]? = some fi) (hc : fi.code = .wasm fn)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (exits : ResultExits P host rs.length
      ⟨s, Frame.forCall fi.module args fn.locals, expression fn.body⟩) :
    Entry.Finishes P host (invoke s a args) dest r ↔
      dest.frame = {} ∧ dest.code = r.toAdmin ∧ (∀ vs, r = .values vs → vs.length = rs.length) ∧
      ∃ g, Steps P host ⟨s, Frame.forCall fi.module args fn.locals, expression fn.body⟩
        ⟨dest.store, g, r.toAdmin⟩ :=
  Proofs.Wasm.Execution.Core.Entry.Invocation.invoke_result_iff hf hc he hn exits

end Silmaril.Wasm.Execution.Core.Entry.Invocation
