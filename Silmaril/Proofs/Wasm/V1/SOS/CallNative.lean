module
public import Silmaril.Wasm.V1.SOS.CallNative.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallNativeContinuation
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallNative.Proofs
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
variable {host : NativeHost} {n : Nat}

theorem call_step (s : NativeStore) (p : Values) (tail : List Admin) :
    Step host (wrap s (values p ++ .source (.call ⟨0⟩) :: tail))
      (wrap s (values p ++ .invoke ⟨0⟩ :: tail)) := by
  exact generic_call_step s frame p tail ⟨0⟩ ⟨0⟩ rfl

theorem host_return (s t : NativeStore) (p : Values) (tail : List Admin) (r : NativeResult)
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (hh : host () s [] (.returned t r)) :
    Step host (wrap s (values p ++ .invoke ⟨0⟩ :: tail)) (wrap t (values p ++ result r ++ tail)) := by
  exact generic_host_return s t frame p tail ⟨0⟩ () r hf hh

theorem continuation_values (s t : NativeStore) (p q : Values) (tail : List Admin)
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (hh : host () s [] (.returned t (.values q))) :
    Steps host (wrap s (values p ++ .source (.call ⟨0⟩) :: tail)) (wrap t (values (p++q) ++ tail)) := by
  exact generic_continuation_values s t frame p q tail ⟨0⟩ ⟨0⟩ () rfl hf hh

theorem clear_trap (t : NativeStore) (p : Values) (tail : List Admin) :
    Steps host (wrap t (values p ++ .trap :: tail)) (wrap t [.trap]) := by
  exact generic_clear_trap t frame p tail

theorem continuation_trap (s t : NativeStore) (p : Values) (tail : List Admin)
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (hh : host () s [] (.returned t .trap)) :
    Steps host (wrap s (values p ++ .source (.call ⟨0⟩) :: tail)) (wrap t [.trap]) :=
  generic_continuation_trap s t frame p tail ⟨0⟩ ⟨0⟩ () rfl hf hh

theorem segment_remaining_le {a b : Nat} {p q : Values} {s t : NativeStore}
    (h : Segment host a p s b q t) : b ≤ a := by
  induction h with
  | initial => exact Nat.le_refl _
  | values _ _ ih => omega

theorem segment_trans {a b c : Nat} {p q r : Values} {s t u : NativeStore}
    (h₁ : Segment host a p s b q t) (h₂ : Segment host b q t c r u) : Segment host a p s c r u := by
  induction h₂ with
  | initial => exact h₁
  | values _ hh ih => exact .values ih hh

theorem lookup_of_after (h : LookupAfter host n) : Lookup host n := by
  intro k p s hp
  cases hp with
  | initial => rfl
  | values prior hh => exact h _ _ _ _ _ prior hh (by omega)

theorem segment_continuation {a b : Nat} {p q : Values} {s t : NativeStore}
    (h : Segment host a p s b q t)
    (hl : ∀ k v u, Segment host a p s (k+1) v u → u.funcs[0]? = some (.host ⟨[], []⟩ ())) :
    Steps host (body a p s) (body b q t) := by
  induction h with
  | initial => exact .refl
  | @values k p q s t prior hh ih =>
    have hc := continuation_values s t p q (calls k) (hl _ _ _ prior) hh
    exact ih.trans (by simpa only [body, calls, List.replicate_succ] using hc)

theorem initial_body (n : Nat) (host : NativeHost) :
    Step host (NoStart.initial (CallSequence.prepared n)) (body n [] (CallSequence.prepared n).store) := by
  simpa [NoStart.initial, CallSequence.prepared, CallSequence.function, body, calls, wrap, frame,
    CallerStart.outer, values, expression, List.map_replicate, CallerStart.prepared, HostTransport.nativeStore] using
    (Step.invokeWasm (host := host) (CallSequence.prepared n).store frame ⟨1⟩ ⟨[], []⟩
      (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) (CallSequence.function n) [] rfl rfl (by decide))

theorem history_reached (hl : Lookup host n) {k : Nat} {p : Values} {s : NativeStore}
    (hp : History host n k p s) : Steps host (NoStart.initial (CallSequence.prepared n)) (body k p s) :=
  (Relation.ReflTransGen.single (initial_body n host)).trans (segment_continuation hp hl)

theorem outcome_frame (hl : Lookup host n) {t : NativeStore} {r : NativeResult} (hr : Outcome host n t r) :
    Steps host (NoStart.initial (CallSequence.prepared n))
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult t r)) := by
  cases hr with
  | @values p t hp =>
    apply (history_reached hl hp).trans
    apply Relation.ReflTransGen.single
    simpa only [body, calls, List.replicate_zero, List.append_nil, wrap, CallerStart.config, result] using
      (Step.frame (Step.pure (host := host) t frame (.labelDone 0 [] p)) 0 frame)
  | @trap k p s t hp hh =>
    have hc : Steps host (body (k+1) p s) (wrap t [.trap]) := by
      simpa only [body, calls, List.replicate_succ] using continuation_trap s t p (calls k) (hl _ _ _ hp) hh
    exact (history_reached hl hp).trans (hc.trans
      (Relation.ReflTransGen.single (.frame (.pure _ _ (.labelTrap 0 [])) 0 frame)))

theorem instantiate_of_outcome (hl : Lookup host n) {t : NativeStore} {r : NativeResult}
    (hr : Outcome host n t r) (hv : CallerStart.VoidResult r) :
    Instantiation host HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] t (CallSequence.prepared n).module r := by
  have hc : Step host (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult t r))
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.done t r)) := by
    cases r with
    | trap => exact .pure _ _ (.frameTrap 0 frame)
    | values p =>
      change p = [] at hv
      subst p
      exact .pure _ _ (.frameDone 0 frame [] rfl)
  exact ⟨CallSequence.valid n, CallSequence.imports n, CallSequence.prepared n, CallSequence.prepare_exact n, rfl,
    (outcome_frame hl hr).trans (Relation.ReflTransGen.single hc)⟩
end Silmaril.Wasm.V1.SOS.CallNative.Proofs
