module

public import Silmaril.Wasm.V1.SOS.FrameTrap.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.FrameTrap.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

 theorem pure_no_trap {before after : List Admin} (h : PureStep before after)
    (he : before = [.trap]) : False := by
  cases h <;> simp_all [values, value]

 theorem no_trap {H : Type} {host : HostSemantics H} {c d : Config H}
    (h : Step host c d) (he : c.code = [.trap]) : False := by
  induction h with
  | pure s f hp => exact pure_no_trap hp he
  | context h vs tail ih =>
    rcases List.append_eq_singleton_iff.mp he with ⟨hb, ht⟩ | ⟨hb, ht⟩
    · have hn := h.firstRedex_ne_none
      have : _ = [] ∧ _ = [] := List.append_eq_nil_iff.mp hb
      simp_all
    · rcases List.append_eq_singleton_iff.mp hb with ⟨hv, hc⟩ | ⟨hv, hc⟩
      · exact ih hc
      · have hn := h.firstRedex_ne_none
        simp_all
  | invokeWasm | invokeHost | invokeHostDiverges =>
    have hx := congrArg firstRedex he
    simp [firstRedex, asValue?] at hx
  | _ => simp_all [value]

 theorem pure_frame {n : Nat} {f : Frame} {after : List Admin}
    (h : PureStep [.frame n f [.trap]] after) : after = [.trap] := by
  generalize he : ([.frame n f [.trap]] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  rename_i extra vs tail arity
  obtain ⟨_, _, he⟩ := he
  have hx := congrArg firstRedex he
  change some .trap = firstRedex (values extra ++ (values vs ++ .source .return_ :: tail)) at hx
  simp [firstRedex, asValue?] at hx

 theorem native_frame {H : Type} {host : HostSemantics H} {s : Store H}
    {outer inner : Frame} {n : Nat} {d : Config H}
    (h : Step host ⟨s, outer, [.frame n inner [.trap]]⟩ d) :
    d = ⟨s, outer, [.trap]⟩ := by
  obtain ⟨hf, hi | ⟨after, hp, hs, hc⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, body, h, _⟩ := hi
    exact (no_trap h rfl).elim
  · have ha := pure_frame hp
    cases d
    simp_all [values]

 theorem step_rule {H : Type} {c d : Config H} : step c = .next d ↔ Rule c d := by
  constructor
  · unfold step
    split
    · intro h; cases h
    · rename_i n inner hc
      intro h; cases h
      cases c with | mk s f code =>
        change code = _ at hc
        subst code; exact .trap _ _ _ _
    · cases he : EmptyFrame.step c <;> simp only [reduceCtorEq, Outcome.next.injEq, false_implies]
      intro hd; subst d
      exact .base (EmptyFrame.step_iff_rule.mp he)
  · intro h; cases h with
    | base h => cases h; rfl
    | trap => rfl

 theorem rule_native {H : Type} (host : HostSemantics H) {c d : Config H}
    (h : Rule c d) : Step host c d := by
  cases h with
  | base h =>
    cases h
    exact .pure _ _ (.frameDone 0 _ [] rfl)
  | trap => exact .pure _ _ (.frameTrap _ _)

 theorem native_rule {H : Type} {host : HostSemantics H} {c d : Config H}
    (ha : admitted c = true) (h : Step host c d) : Rule c d := by
  unfold admitted at ha
  split at ha
  · rename_i he
    exact (no_trap h he).elim
  · rename_i n inner he
    cases c with | mk s f code =>
      change code = _ at he
      subst code
      have hd := native_frame h
      subst d; exact .trap _ _ _ _
  · exact .base (EmptyFrame.step_iff_rule.mp
      ((EmptyFrame.step_iff_native host ha).mpr h))

 theorem trapped_iff {H : Type} (c : Config H) :
    step c = .trapped ↔ c.code = [.trap] := by
  unfold step
  split
  · simp_all
  · rename_i n inner hc
    constructor
    · intro h; cases h
    · intro h; rw [hc] at h; cases h
  · rename_i ht hf
    cases EmptyFrame.step c <;> simp_all

 theorem run_sound {H : Type} (host : HostSemantics H) (fuel : Nat) (c : Config H) :
    Steps host c (run fuel c).1 := by
  induction fuel generalizing c with
  | zero => exact .refl
  | succ n ih =>
    simp only [run]
    cases hs : step c with
    | next d => exact ((rule_native host (step_rule.mp hs)).steps).trans (ih d)
    | returned => exact .refl
    | trapped => exact .refl
    | blocked => exact .refl
    | outside => exact .refl
end Silmaril.Wasm.V1.SOS.FrameTrap.Proofs
