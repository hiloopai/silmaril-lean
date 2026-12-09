module

public import Silmaril.Wasm.V1.SOS.EmptyFrame.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.EmptyFrame.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

 theorem no_empty {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
    {d : Config H} (h : Step host ⟨s, f, []⟩ d) : False := by
  have := h.firstRedex_ne_none
  exact this rfl

 theorem pure_empty_frame {n : Nat} {f : Frame} {after : List Admin}
    (h : PureStep [.frame n f []] after) : n = 0 ∧ after = [] := by
  generalize he : ([.frame n f []] : List Admin) = before at h
  cases h <;> simp_all [values, value, List.append_eq_nil_iff]

 theorem native_frame {H : Type} {host : HostSemantics H} {s : Store H}
    {outer inner : Frame} {n : Nat} {d : Config H}
    (h : Step host ⟨s, outer, [.frame n inner []]⟩ d) :
    n = 0 ∧ d = ⟨s, outer, []⟩ := by
  obtain ⟨hf, hi | ⟨after, hp, hs, hc⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, body, h, _⟩ := hi
    exact (no_empty h).elim
  · obtain ⟨hn, ha⟩ := pure_empty_frame hp
    cases d
    simp_all [values]

 theorem step_rule {H : Type} {c d : Config H} : step c = .next d ↔ Rule c d := by
  constructor
  · cases c with | mk s f code =>
      cases code with
      | nil => simp [step]
      | cons a tail =>
        cases a <;> try { simp [step] }
        rename_i n inner body
        cases tail <;> cases body <;> cases n <;> simp [step]
        intro h; cases h; exact Rule.done _ _ _
  · intro h; cases h; rfl

 theorem rule_native {H : Type} (host : HostSemantics H) {c d : Config H}
    (h : Rule c d) : Step host c d := by
  cases h
  exact .pure _ _ (.frameDone 0 _ [] rfl)

 theorem native_rule {H : Type} {host : HostSemantics H} {c d : Config H}
    (ha : admitted c = true) (h : Step host c d) : Rule c d := by
  cases c with | mk s f code =>
    cases code with
    | nil => exact (no_empty h).elim
    | cons a tail =>
      cases a <;> try { simp [admitted] at ha }
      rename_i n inner body
      cases tail <;> cases body <;> simp [admitted] at ha
      obtain ⟨hn, hd⟩ := native_frame h
      subst n; subst d
      exact .done _ _ _

 theorem run_sound {H : Type} (host : HostSemantics H) (fuel : Nat) (c : Config H) :
    Steps host c (run fuel c).1 := by
  induction fuel generalizing c with
  | zero => exact .refl
  | succ n ih =>
    simp only [run]
    cases hs : step c with
    | next d => exact ((rule_native host (step_rule.mp hs)).steps).trans (ih d)
    | returned => exact .refl
    | blocked => exact .refl
    | outside => exact .refl

end Silmaril.Wasm.V1.SOS.EmptyFrame.Proofs
