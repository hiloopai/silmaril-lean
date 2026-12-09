module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Calls
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

theorem pure_trap_after {before after : List Admin} (hp : PureStep before after)
    (hc : firstRedex before = some .trap) : after = [.trap] := by
  cases hp <;> first
    | rfl
    | (try simp only [firstRedex_value_cons] at hc)
      simp [firstRedex_cons, asValue?] at hc

theorem trap_inv {H : Type} {host : HostSemantics H} {c d : V1.Execution.Config H}
    (h : Step host c d) {p : List Value} {tail : List Admin}
    (hc : c.code = values p ++ .trap :: tail) :
    d.store = c.store ∧ d.frame = c.frame ∧ ∃ q rest, d.code = values q ++ .trap :: rest := by
  induction h generalizing p tail with
  | pure s f hp =>
    simp only at hc
    have he := pure_trap_after hp (by rw [hc]; simp [firstRedex_cons, asValue?])
    exact ⟨rfl, rfl, [], [], by simpa [values] using he⟩
  | context h ws tl ih =>
    rename_i s s' f f' before after
    replace hc : values ws ++ before ++ tl = values p ++ .trap :: tail := hc
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h.firstRedex_ne_none
    have hxt : x = AdminInstr.trap := by
      have h1 : firstRedex (values ws ++ before ++ tl) = some x := by simp [hx]
      rw [hc] at h1
      simpa [firstRedex_cons, asValue?] using h1.symm
    subst hxt
    obtain ⟨pre, tail₁, hb⟩ := firstRedex_eq_some hx
    obtain ⟨hs, hf, q, rest, he⟩ := ih hb
    refine ⟨hs, hf, ws ++ q, rest ++ tl, ?_⟩
    change after = values q ++ .trap :: rest at he
    simp only [he, values_append, List.append_assoc, List.cons_append]
  | _ =>
    have hr := congrArg firstRedex hc
    simp only [firstRedex_append, firstRedex_values, Option.none_or, firstRedex_value_cons] at hr
    simp [firstRedex_cons, asValue?] at hr

theorem pure_label_trapped {n : Nat} {cont : Expr} {after : List Admin}
    {p : List Value} {tail : List Admin}
    (h : PureStep [.label n cont (values p ++ .trap :: tail)] after) : after = [.trap] := by
  generalize he : ([.label n cont (values p ++ .trap :: tail)] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  all_goals obtain ⟨_, _, he⟩ := he
  all_goals have hx := congrArg firstRedex he
  all_goals simp only [map_values, firstRedex_append, firstRedex_values, Option.none_or] at hx
  all_goals simp [firstRedex, asValue?] at hx

theorem trapped_successor {k : Nat} {host : NativeHost k} {p : Values} {tail : List Admin}
    {s : NativeStore k} {d : V1.Execution.Config (Fin k)} (h : Step host (trapped p tail s) d) :
    (∃ q rest, d = trapped q rest s) ∨ d = nativeResultFrame s .trap := by
  obtain ⟨hf, hi | ⟨after, hp, _, _⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, code, hi, hc⟩ := hi
    rcases hi.label_inv (p := []) (q := []) rfl with ⟨body, hb, hcode⟩ | ⟨after, hp, hs, hfr, hcode⟩
    · obtain ⟨hs, hfr, q, rest, he⟩ := trap_inv hb (p := p) (tail := tail) rfl
      refine .inl ⟨q, rest, ?_⟩
      cases d
      simp_all [trapped, nativeWrap, values]
    · have he := pure_label_trapped hp
      right
      cases d
      simp_all [trapped, nativeWrap, nativeResultFrame, result, values]
  · exact (CallerStart.pure_frame_label hp).elim

/-- A genuinely partial native trap-values cleanup: retain the outer prefix AND the pending tail. -/
theorem trap_prefix_step {k : Nat} (host : NativeHost k) (s : NativeStore k) (p : Values) (v : Value) (tail : List Admin) :
    Step host (trapped (p ++ [v]) tail s) (trapped p tail s) := by
  have h := Step.frame (Step.label (Step.context (Step.pure (host := host) s (nativeFrame k)
    (.trapValues v [] [])) p tail) 0 []) 0 (nativeFrame k)
  simpa [trapped, nativeWrap, values, List.map_append, List.append_assoc] using h

/-- A genuinely partial native trap-tail cleanup: retain the complete value prefix and the remaining tail. -/
theorem trap_tail_step {k : Nat} (host : NativeHost k) (s : NativeStore k) (p : Values) (x : Admin) (tail : List Admin) :
    Step host (trapped p (x :: tail) s) (trapped p tail s) := by
  have h := Step.frame (Step.label (Step.context (Step.pure (host := host) s (nativeFrame k) (.trapTail x [])) p tail) 0 []) 0 (nativeFrame k)
  simpa [trapped, nativeWrap, List.append_assoc] using h
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
