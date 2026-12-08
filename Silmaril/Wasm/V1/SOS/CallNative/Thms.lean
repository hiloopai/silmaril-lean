module
public import Silmaril.Wasm.V1.SOS.CallNative.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallNative
import Silmaril.Proofs.Wasm.V1.SOS.CallNativeBridge
import Silmaril.Proofs.Wasm.V1.SOS.CallNativeContinuation
import Silmaril.Proofs.Wasm.V1.SOS.CallNativeInstances
import Silmaril.Proofs.Wasm.V1.SOS.CallNativeTransport
import Silmaril.Proofs.Wasm.V1.SOS.CallNativeWitness

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallNative
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.Lime1.Execution.ToCore
variable {host : NativeHost} {src : NativeHost} {R : CallSequence.Replies} {n : Nat}

theorem call_step (s : NativeStore) (p : Values) (tail : List Admin) :
    Step host (wrap s (values p ++ .source (.call ⟨0⟩) :: tail))
      (wrap s (values p ++ .invoke ⟨0⟩ :: tail)) := Proofs.call_step s p tail

theorem host_return (s t : NativeStore) (p : Values) (tail : List Admin) (r : NativeResult)
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (hh : host () s [] (.returned t r)) :
    Step host (wrap s (values p ++ .invoke ⟨0⟩ :: tail)) (wrap t (values p ++ result r ++ tail)) := Proofs.host_return s t p tail r hf hh

theorem continuation_values (s t : NativeStore) (p q : Values) (tail : List Admin)
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (hh : host () s [] (.returned t (.values q))) :
    Steps host (wrap s (values p ++ .source (.call ⟨0⟩) :: tail)) (wrap t (values (p++q) ++ tail)) := Proofs.continuation_values s t p q tail hf hh

theorem clear_trap (t : NativeStore) (p : Values) (tail : List Admin) :
    Steps host (wrap t (values p ++ .trap :: tail)) (wrap t [.trap]) := Proofs.clear_trap t p tail

theorem continuation_trap (s t : NativeStore) (p : Values) (tail : List Admin)
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (hh : host () s [] (.returned t .trap)) :
    Steps host (wrap s (values p ++ .source (.call ⟨0⟩) :: tail)) (wrap t [.trap]) := Proofs.continuation_trap s t p tail hf hh

theorem segment_remaining_le {a b : Nat} {p q : Values} {s t : NativeStore}
    (h : Segment host a p s b q t) : b ≤ a := Proofs.segment_remaining_le h

theorem segment_trans {a b c : Nat} {p q r : Values} {s t u : NativeStore}
    (h₁ : Segment host a p s b q t) (h₂ : Segment host b q t c r u) : Segment host a p s c r u := Proofs.segment_trans h₁ h₂

theorem lookup_of_after (h : LookupAfter host n) : Lookup host n := Proofs.lookup_of_after h

theorem segment_continuation {a b : Nat} {p q : Values} {s t : NativeStore}
    (h : Segment host a p s b q t)
    (hl : ∀ k v u, Segment host a p s (k+1) v u → u.funcs[0]? = some (.host ⟨[], []⟩ ())) :
    Steps host (body a p s) (body b q t) := Proofs.segment_continuation h hl

theorem initial_body (n : Nat) (host : NativeHost) :
    Step host (NoStart.initial (CallSequence.prepared n)) (body n [] (CallSequence.prepared n).store) := Proofs.initial_body n host

theorem history_reached (hl : Lookup host n) {k : Nat} {p : Values} {s : NativeStore}
    (hp : History host n k p s) : Steps host (NoStart.initial (CallSequence.prepared n)) (body k p s) := Proofs.history_reached hl hp

theorem outcome_frame (hl : Lookup host n) {t : NativeStore} {r : NativeResult} (hr : Outcome host n t r) :
    Steps host (NoStart.initial (CallSequence.prepared n))
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult t r)) := Proofs.outcome_frame hl hr

theorem instantiate_of_outcome (hl : Lookup host n) {t : NativeStore} {r : NativeResult}
    (hr : Outcome host n t r) (hv : CallerStart.VoidResult r) :
    Instantiation host HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] t (CallSequence.prepared n).module r := Proofs.instantiate_of_outcome hl hr hv

theorem initial_related (n : Nat) : CallerPolicy.StoreRel (CallSequence.prepared n).store (CallSequence.store n) := Proofs.initial_related n

theorem history_lift (hs : ReplyLift src R n) {k : Nat} {p : Values} {cs : Silmaril.Wasm.Execution.Core.Store Unit}
    (h : CallSequence.History R n k p cs) : ∃ ns, History src n k p ns ∧ CallerPolicy.StoreRel ns cs := Proofs.history_lift hs h

theorem outcome_lift (hs : ReplyLift src R n) {ct : Silmaril.Wasm.Execution.Core.Store Unit} {r : NativeResult}
    (hr : CallSequence.Outcome R n ct r) : ∃ nt, Outcome src n nt r ∧ CallerPolicy.StoreRel nt ct := Proofs.outcome_lift hs hr

theorem native_of_core_outcome (hs : ReplyLift src R n) (hl : Lookup src n)
    {ct : Silmaril.Wasm.Execution.Core.Store Unit} {r : NativeResult}
    (hr : CallSequence.Outcome R n ct r) (hv : CallerStart.VoidResult r) :
    ∃ nt, V1.Execution.Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r ∧ CallerPolicy.StoreRel nt ct := Proofs.native_of_core_outcome hs hl hr hv

theorem transported_finish {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    {nt : NativeStore} {r : NativeResult}
    (hn : V1.Execution.Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r) :
    ∃ d, Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host (CallSequence.entry n) d r.toCore ∧
      CallerPolicy.StoreRel nt d.store := Proofs.transported_finish hl hc hn

theorem projected_instantiation_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n)
    (hs : ReplyLift src R n) (hln : Lookup src n)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (P : Silmaril.Wasm.Execution.Core.Store Unit → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r ∧ P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, CallSequence.Outcome R n ct r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase ct) := Proofs.projected_instantiation_iff ha hlc hs hln hl hc P r

theorem module_exact {nt : NativeStore} {r : NativeResult} {m : ModuleInst}
    (h : V1.Execution.Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] nt m r) :
    m = (CallSequence.prepared n).module := Proofs.module_exact h

theorem finite_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n)
    (hs : ReplyLift src R n) (hln : Lookup src n)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r) ↔ ∃ nt, Outcome src n nt r ∧ CallerStart.VoidResult r := Proofs.finite_iff ha hlc hs hln hl hc r

theorem projected_finish {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n) (hs : ReplyLift src R n) (hln : Lookup src n)
    {c d : Silmaril.Wasm.Execution.Core.Config Unit} {res : Silmaril.Wasm.Execution.Core.Result}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec host HostTransport.coreStore (CallSequence.source n) [.func 0] c)
    (hf : Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host c d res) :
    ∃ nt r, V1.Execution.Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r ∧ CallerPolicy.StoreRel nt d.store ∧ d.frame = CallSequence.frame ∧ res = r.toCore := Proofs.projected_finish ha hlc hs hln hi hf

theorem bump_wf (s : Silmaril.Wasm.Lime1.Execution.Store Unit) (h : Silmaril.Wasm.Lime1.Execution.StoreWF s) :
    Silmaril.Wasm.Lime1.Execution.StoreWF (bump s) := Proofs.bump_wf s h

theorem bump_frontier (s : Silmaril.Wasm.Lime1.Execution.Store Unit) :
    Silmaril.Wasm.Lime1.Execution.StoreExt s (bump s) := Proofs.bump_frontier s

theorem erase_bump (s : Silmaril.Wasm.Execution.Core.Store Unit) :
    Store.erase (CallSequence.bump s) = CallSequence.bump (Store.erase s) := Proofs.erase_bump s

theorem bump_square (s : Silmaril.Wasm.Lime1.Execution.Store Unit) :
    (bump s).toCore = CallSequence.bump s.toCore := Proofs.bump_square s

theorem related_length {ns : NativeStore} {cs : Silmaril.Wasm.Execution.Core.Store Unit}
    (h : CallerPolicy.StoreRel ns cs) : cs.globals.length = ns.globals.length := Proofs.related_length h

theorem related_bump {ns : NativeStore} {cs : Silmaril.Wasm.Execution.Core.Store Unit}
    (h : CallerPolicy.StoreRel ns cs) : CallerPolicy.StoreRel (bump ns) (CallSequence.bump cs) := Proofs.related_bump h

theorem runtime_compatible (reply : Nat → NativeResult) :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost reply) (runtimeHost reply) := Proofs.runtime_compatible reply

theorem core_compatible (reply : Nat → NativeResult) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply) (coreHost reply) := Proofs.core_compatible reply

theorem runtime_history_funcs (reply : Nat → NativeResult) {n k : Nat} {p : Values} {s : NativeStore}
    (hp : History (runtimeHost reply) n k p s) : s.funcs = (CallSequence.prepared n).store.funcs := Proofs.runtime_history_funcs reply hp

theorem runtime_lookup (reply : Nat → NativeResult) (n : Nat) : Lookup (runtimeHost reply) n := Proofs.runtime_lookup reply n

theorem runtime_reply_lift (reply : Nat → NativeResult) (n : Nat) :
    ReplyLift (runtimeHost reply) (coreReplies reply) n := Proofs.runtime_reply_lift reply n

theorem allocated_wf (n : Nat) : Silmaril.Wasm.Lime1.Execution.StoreWF ((CallSequence.prepared n).store.mapCode V1.Func.toLime) := Proofs.allocated_wf n

theorem initial_core_related (n : Nat) :
    Transport.CoreRelated (NoStart.initial (CallSequence.prepared n)) (CallSequence.invocation n) := Proofs.initial_core_related n

theorem transported_steps {src : NativeHost} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit} {n : Nat} {c : V1.Execution.Config Unit}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hs : V1.Execution.Steps src (NoStart.initial (CallSequence.prepared n)) c) :
    ∃ d, Silmaril.Wasm.Execution.Core.Instantiate .spec host HostTransport.coreStore (CallSequence.source n) [.func 0] (CallSequence.entry n) ∧
      Silmaril.Wasm.Execution.Core.Steps .spec host (CallSequence.entry n) d ∧ Transport.CoreRelated c d := Proofs.transported_steps hl hc hs

theorem transported_history {src : NativeHost} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit} {n k : Nat} {p : Values} {s : NativeStore}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hlookup : Lookup src n) (hh : History src n k p s) :
    ∃ d, Silmaril.Wasm.Execution.Core.Instantiate .spec host HostTransport.coreStore (CallSequence.source n) [.func 0] (CallSequence.entry n) ∧
      Silmaril.Wasm.Execution.Core.Steps .spec host (CallSequence.entry n) d ∧ Transport.CoreRelated (body k p s) d := Proofs.transported_history hl hc hlookup hh

theorem lookup_zero (host : NativeHost) : Lookup host 0 := Proofs.lookup_zero host

theorem zero_instantiation (host : NativeHost) :
    Instantiation host HostTransport.nativeStore (CallSequence.sourceModule 0) [.func ⟨0⟩]
      (CallSequence.prepared 0).store (CallSequence.prepared 0).module (.values []) := Proofs.zero_instantiation host

theorem count_segment (a k : Nat) (p : Values) (s : NativeStore) :
    Segment (runtimeHost emptyReply) (k+a) p s k p ((bump^[a]) s) := Proofs.count_segment a k p s

theorem count_history (n : Nat) : History (runtimeHost emptyReply) n 0 [] ((bump^[n]) (CallSequence.prepared n).store) := Proofs.count_history n

theorem count_instantiation (n : Nat) :
    Instantiation (runtimeHost emptyReply) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      ((bump^[n]) (CallSequence.prepared n).store) (CallSequence.prepared n).module (.values []) := Proofs.count_instantiation n

theorem count_globals (n : Nat) : ((bump^[n]) (CallSequence.prepared n).store).globals = List.replicate n HostMutation.global := Proofs.count_globals n

theorem three_word_history : History (runtimeHost wordReply) 3 0 [.int .i32 7, .int .i32 8, .int .i32 9]
    (bump (bump (bump (CallSequence.prepared 3).store))) := Proofs.three_word_history

theorem three_word_frame : Steps (runtimeHost wordReply) (NoStart.initial (CallSequence.prepared 3))
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult (bump (bump (bump (CallSequence.prepared 3).store)))
      (.values [.int .i32 7, .int .i32 8, .int .i32 9]))) := Proofs.three_word_frame

theorem third_trap_instantiation (k : Nat) :
    Instantiation (runtimeHost thirdTrapReply) HostTransport.nativeStore (CallSequence.sourceModule (k+3)) [.func ⟨0⟩]
      (bump (bump (bump (CallSequence.prepared (k+3)).store))) (CallSequence.prepared (k+3)).module .trap := Proofs.third_trap_instantiation k

theorem runtime_projected_iff (reply : Nat → NativeResult) (n : Nat)
    (P : Silmaril.Wasm.Execution.Core.Store Unit → Prop) (r : NativeResult) :
    (∃ nt, Instantiation (runtimeHost reply) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r ∧ P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, CallSequence.Outcome (coreReplies reply) n ct r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase ct) := Proofs.runtime_projected_iff reply n P r

theorem word_no_instantiation (n : Nat) (hn : 0 < n) (t : NativeStore) (m : ModuleInst) (r : NativeResult) :
    ¬ Instantiation (runtimeHost wordReply) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] t m r := Proofs.word_no_instantiation n hn t m r

theorem three_word_terminal : FamilyInversion.Terminal (runtimeHost wordReply)
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult (bump (bump (bump (CallSequence.prepared 3).store)))
      (.values [.int .i32 7, .int .i32 8, .int .i32 9]))) := Proofs.three_word_terminal

theorem transported_three_word : ∃ d,
    Silmaril.Wasm.Execution.Core.Instantiate .spec (coreHost wordReply) HostTransport.coreStore (CallSequence.source 3) [.func 0] (CallSequence.entry 3) ∧
    Silmaril.Wasm.Execution.Core.Steps .spec (coreHost wordReply) (CallSequence.entry 3) d ∧
    Transport.CoreRelated (CallerStart.config HostTransport.nativeStore ⟨0⟩
      (.frameResult (bump (bump (bump (CallSequence.prepared 3).store))) (.values [.int .i32 7, .int .i32 8, .int .i32 9]))) d := Proofs.transported_three_word

theorem generic_call_step {H : Type} {host : HostSemantics H}
    (s : Store H) (f : Frame) (p : Values) (tail : List Admin) (x : FuncIdx) (a : FuncAddr)
    (hm : f.module.funcs[x.toNat]? = some a) :
    Step host ⟨s, f, [.frame 0 f [.label 0 [] (values p ++ .source (.call x) :: tail)]]⟩
      ⟨s, f, [.frame 0 f [.label 0 [] (values p ++ .invoke a :: tail)]]⟩ :=
  Proofs.generic_call_step s f p tail x a hm

theorem generic_host_return {H : Type} {host : HostSemantics H}
    (s t : Store H) (f : Frame) (p : Values) (tail : List Admin) (a : FuncAddr) (hh : H) (r : NativeResult)
    (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ hh)) (ho : host hh s [] (.returned t r)) :
    Step host ⟨s, f, [.frame 0 f [.label 0 [] (values p ++ .invoke a :: tail)]]⟩
      ⟨t, f, [.frame 0 f [.label 0 [] (values p ++ result r ++ tail)]]⟩ :=
  Proofs.generic_host_return s t f p tail a hh r hf ho

theorem generic_continuation_values {H : Type} {host : HostSemantics H}
    (s t : Store H) (f : Frame) (p q : Values) (tail : List Admin)
    (x : FuncIdx) (a : FuncAddr) (hh : H) (hm : f.module.funcs[x.toNat]? = some a)
    (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ hh)) (ho : host hh s [] (.returned t (.values q))) :
    Steps host ⟨s, f, [.frame 0 f [.label 0 [] (values p ++ .source (.call x) :: tail)]]⟩
      ⟨t, f, [.frame 0 f [.label 0 [] (values (p++q) ++ tail)]]⟩ :=
  Proofs.generic_continuation_values s t f p q tail x a hh hm hf ho

theorem generic_clear_trap {H : Type} {host : HostSemantics H}
    (t : Store H) (f : Frame) (p : Values) (tail : List Admin) :
    Steps host ⟨t, f, [.frame 0 f [.label 0 [] (values p ++ .trap :: tail)]]⟩
      ⟨t, f, [.frame 0 f [.label 0 [] [.trap]]]⟩ :=
  Proofs.generic_clear_trap t f p tail

theorem generic_continuation_trap {H : Type} {host : HostSemantics H}
    (s t : Store H) (f : Frame) (p : Values) (tail : List Admin)
    (x : FuncIdx) (a : FuncAddr) (hh : H) (hm : f.module.funcs[x.toNat]? = some a)
    (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ hh)) (ho : host hh s [] (.returned t .trap)) :
    Steps host ⟨s, f, [.frame 0 f [.label 0 [] (values p ++ .source (.call x) :: tail)]]⟩
      ⟨t, f, [.frame 0 f [.label 0 [] [.trap]]]⟩ :=
  Proofs.generic_continuation_trap s t f p tail x a hh hm hf ho
end Silmaril.Wasm.V1.SOS.CallNative
