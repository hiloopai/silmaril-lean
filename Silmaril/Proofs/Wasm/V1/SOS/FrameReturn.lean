module

public import Silmaril.Wasm.V1.SOS.FrameReturn.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.FrameReturn.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

 theorem pure_no_return {before after : List Admin} (h : PureStep before after) :
    firstRedex before ≠ some (.source .return_) := by
  cases h <;>
    (try simp only [firstRedex_value_cons, firstRedex_append, firstRedex_values,
      Option.none_or]) <;> simp [firstRedex, asValue?]

 theorem no_return {H : Type} {host : HostSemantics H} {c d : Config H}
    (h : Step host c d) : firstRedex c.code ≠ some (.source .return_) := by
  induction h with
  | pure s f hp => exact pure_no_return hp
  | context h vs tail ih =>
    have hn := h.firstRedex_ne_none
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hn
    simpa [hx] using ih
  | _ =>
    simp only [firstRedex_value_cons, firstRedex_append, firstRedex_values,
      Option.none_or]
    simp [firstRedex, asValue?]

 theorem pure_frame {n : Nat} {f : Frame} {vs : List Value} {after : List Admin}
    (h : PureStep [.frame n f (values vs ++ [.source .return_])] after) :
    ∃ extra kept, vs = extra ++ kept ∧ kept.length = n ∧ after = values kept := by
  generalize he : ([.frame n f (values vs ++ [.source .return_])] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  case frameDone n' f' ws arity =>
    obtain ⟨_, _, he⟩ := he
    have hx := congrArg firstRedex he
    change firstRedex (values vs ++ [.source .return_]) = firstRedex (values ws) at hx
    simp [firstRedex, asValue?] at hx
  case frameReturn n' f' extra kept tail arity =>
    obtain ⟨_, _, he⟩ := he
    have he' : values vs ++ .source .return_ :: [] =
        values (extra ++ kept) ++ .source .return_ :: tail := by
      simpa [values, List.map_append, List.append_assoc] using he
    obtain ⟨hv, _, _⟩ := values_cons_inj rfl rfl he'
    exact ⟨extra, kept, hv, arity, rfl⟩
  case frameTrap n' f' =>
    obtain ⟨_, _, he⟩ := he
    have hx := congrArg firstRedex he
    change firstRedex (values vs ++ [.source .return_]) = some .trap at hx
    simp [firstRedex, asValue?] at hx

 theorem native {H : Type} {host : HostSemantics H} {e : Entry H} {d : Config H}
    (ha : admitted e) (h : Step host e.source d) :
    e.operands.length = e.arity ∧ d = e.residual := by
  obtain ⟨hf, hi | ⟨after, hp, hs, hc⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, body, h, _⟩ := hi
    have hn := no_return h
    simp [firstRedex, asValue?] at hn
  · obtain ⟨extra, kept, hv, hk, hr⟩ := pure_frame hp
    have hl := congrArg List.length hv
    simp only [List.length_append] at hl
    unfold admitted at ha
    have hz : extra.length = 0 := by omega
    have he : extra = [] := List.eq_nil_of_length_eq_zero hz
    subst extra
    simp only [List.nil_append] at hv
    have hn : e.operands.length = e.arity := by omega
    refine ⟨hn, ?_⟩
    cases d
    simp_all [Entry.source, Entry.residual, values]

 theorem step_rule {H : Type} {e : Entry H} {d : Config H} :
    step e = .next d ↔ Rule e d := by
  unfold step
  split
  · constructor
    · intro h; cases h; exact .returned (by assumption)
    · intro h; cases h; rfl
  · split <;> constructor
    all_goals intro h; cases h
    all_goals contradiction

 theorem rule_native {H : Type} (host : HostSemantics H) {e : Entry H} {d : Config H}
    (h : Rule e d) : Step host e.source d := by
  cases h with
  | returned ha =>
    exact .pure _ _ (by simpa [Entry.source, Entry.residual, values] using
      (PureStep.frameReturn e.arity e.inner [] e.operands [] ha))

 theorem run_sound {H : Type} (host : HostSemantics H) (fuel : Nat) (e : Entry H) :
    Steps host e.source (run fuel e).1 := by
  cases fuel with
  | zero => exact .refl
  | succ n =>
    cases hs : step e with
    | next d =>
      simp only [run, hs]
      split <;> exact (rule_native host (step_rule.mp hs)).steps
    | blocked => simp only [run, hs]; exact .refl
    | outside => simp only [run, hs]; exact .refl
end Silmaril.Wasm.V1.SOS.FrameReturn.Proofs
