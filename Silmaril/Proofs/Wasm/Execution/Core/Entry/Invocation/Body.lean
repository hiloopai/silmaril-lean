module

public import Silmaril.Wasm.Execution.Core.Entry.Defs
public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Thms
import Silmaril.Wasm.Abstract.HostCall.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Proofs.Wasm.Execution.Core.Entry.Invocation.Split

public section
namespace Silmaril.Proofs.Wasm.Execution.Core.Entry.Invocation

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Numerics
  Silmaril.Wasm.Validation Silmaril.Wasm.Abstract

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {s t : Store H} {a : Nat} {fi : FuncInst H} {ps rs : Ty (.list .val)}
  {args : List Val} {fn : Func} {dest : Config H} {r : Result}

private theorem frame_not_result (n : Nat) (g : Frame) (b : List Admin) (r : Result) :
    [.frame n g b] ≠ r.toAdmin := by
  intro h
  have h' := pastCall_result r
  rw [← h] at h'
  exact h'.2

private theorem unwrap {n : Nat} {f g : Frame} {b : List Admin}
    (stuck : ∀ c, ¬ Step P host ⟨s, g, b⟩ c)
    (run : Entry.Finishes P host ⟨s, f, [.frame n g [.label n [] b]]⟩ dest r) :
    ∃ mid out, LabelExit n [] b mid ∧ FrameExit s g n mid out ∧
      Entry.Finishes P host ⟨s, f, out⟩ dest r := by
  obtain ⟨steps, stop⟩ := run
  rcases steps.cases_head with rfl | ⟨_, first, more⟩
  · exact (frame_not_result _ _ _ _ stop).elim
  rcases first.frame_inv with ⟨_, _, _, h, rfl⟩ | ⟨_, exit, _⟩
  swap
  · exact (frameExit_label exit rfl).elim
  rcases h.label_inv with ⟨_, _, _, inner, _⟩ | ⟨mid, lab, eq⟩
  · exact (stuck _ inner).elim
  cases eq
  rcases more.cases_head with rfl | ⟨_, second, last⟩
  · exact (frame_not_result _ _ _ _ stop).elim
  rcases second.frame_inv with ⟨_, _, _, inner, _⟩ | ⟨out, exit, rfl⟩
  · exact (lab.stuck_out _ inner).elim
  · exact ⟨_, out, lab, exit, last, stop⟩

theorem invoke_body_iff (hf : s.funcs[a]? = some fi) (hc : fi.code = .wasm fn)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length) :
    Entry.Finishes P host (invoke s a args) dest r ↔
      ∃ (c : Config H) (mid out : List Admin),
        Steps P host ⟨s, Frame.forCall fi.module args fn.locals, expression fn.body⟩ c ∧
        LabelExit rs.length [] c.code mid ∧ FrameExit c.store c.frame rs.length mid out ∧
        Entry.Finishes P host ⟨c.store, {}, out⟩ dest r := by
  rw [invoke_eq hf]
  have enter : Step P host ⟨s, {}, vals args ++ [.ref (.func a), .callRefType fi.type]⟩
      ⟨s, {}, [.frame rs.length (Frame.forCall fi.module args fn.locals)
        [.label rs.length [] (expression fn.body)]]⟩ := .callRefFunc trivial hf he hn hc
  constructor
  · rintro ⟨steps, stop⟩
    have stuck : ∀ c, ¬ Step P host dest c := by
      rcases dest with ⟨u, g, b⟩
      change b = _ at stop
      subst b
      exact fun _ => Step.result_stuck r
    rcases steps.cases_head with rfl | ⟨_, first, more⟩
    · exact (stuck _ enter).elim
    rw [Step.callRef_wasm_inv_exact (r := .callRefType fi.type) trivial hf hc he hn first] at more
    obtain ⟨_, count⟩ := stepsN_of_steps more
    obtain ⟨c, _, _, body, done, post⟩ :=
      stepsN_frame_seq_split (ws := []) (rest := []) count stuck
    obtain ⟨mid, out, hl, hex, last⟩ := unwrap done ⟨stepsN_steps post, stop⟩
    exact ⟨c, mid, out, stepsN_steps body, hl, hex, last⟩
  · rintro ⟨⟨u, g, b⟩, mid, out, body, lab, exit, last, stop⟩
    exact ⟨.head enter (((Steps.frame (body.label.tail lab.step)).tail exit.step).trans last), stop⟩

theorem invoke_of_body (hf : s.funcs[a]? = some fi) (hc : fi.code = .wasm fn)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (arity : ∀ vs, r = .values vs → vs.length = rs.length) {g : Frame}
    (body : Steps P host ⟨s, Frame.forCall fi.module args fn.locals, expression fn.body⟩
      ⟨t, g, r.toAdmin⟩) :
    Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r := by
  exact (invoke_body_iff hf hc he hn).mpr
    ⟨_, _, _, body, LabelExit.result r, FrameExit.result r arity, .refl, rfl⟩

theorem invoke_result_iff (hf : s.funcs[a]? = some fi) (hc : fi.code = .wasm fn)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (exits : ResultExits P host rs.length
      ⟨s, Frame.forCall fi.module args fn.locals, expression fn.body⟩) :
    Entry.Finishes P host (invoke s a args) dest r ↔
      dest.frame = {} ∧ dest.code = r.toAdmin ∧ (∀ vs, r = .values vs → vs.length = rs.length) ∧
      ∃ g, Steps P host ⟨s, Frame.forCall fi.module args fn.locals, expression fn.body⟩
        ⟨dest.store, g, r.toAdmin⟩ := by
  constructor
  · intro run
    obtain ⟨⟨u, g, b⟩, mid, out, body, lab, exit, last, stop⟩ :=
      (invoke_body_iff hf hc he hn).mp run
    obtain ⟨q, eq⟩ := exits body lab
    change b = _ at eq
    subst b
    have hl := lab.of_result
    subst mid
    obtain ⟨rfl, _⟩ := exit.of_result
    have hd := from_result last
    subst dest
    change q.toAdmin = r.toAdmin at stop
    rw [stop] at body exit
    exact ⟨rfl, stop, exit.of_result.2, _, body⟩
  · rcases dest with ⟨u, g, b⟩
    rintro ⟨rfl, rfl, arity, _, body⟩
    exact invoke_of_body hf hc he hn arity body

end Silmaril.Proofs.Wasm.Execution.Core.Entry.Invocation
