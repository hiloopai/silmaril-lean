module

public import Silmaril.Wasm.Execution.Core.Inversion.Structured.Defs
public import Silmaril.Wasm.Logic.Total.Defs
public import Silmaril.Wasm.Logic.Strategy.Defs
public import Silmaril.Wasm.Execution.Core.Entry.Defs
import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
import Silmaril.Wasm.Behaviour.Refinement.Interpreter
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Logic.Hoare.Thms
import Silmaril.Wasm.Logic.Total.Thms

public section
namespace Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Execution.Core.Inversion.Structured
  Silmaril.Wasm.Logic.Hoare Silmaril.Wasm.Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {code : List Admin} {Q : Logic.Core.Post H}

private theorem normalize {o : Logic.Core.Outcome} (h : Exits o code) :
    ∃ b, Steps P host ⟨s, f, code⟩ ⟨s, f, b⟩ ∧ o.Ends b := by
  cases o with
  | normal | br | ret | tail => exact ⟨code, .refl, h⟩
  | tailNull => exact h.elim
  | trap =>
    obtain ⟨vs, rest, rfl⟩ := h
    have step := (Entry.Invocation.continuation_iff (P := P) (host := host) (r := .trap)
      (ws := vs) (rest := rest) (dest := ⟨s, f, [.trap]⟩) (fun _ => Step.trap_stuck)).mpr rfl
    exact ⟨[.trap], by simpa [Result.toAdmin] using step, rfl⟩
  | throw addr =>
    obtain ⟨vs, rest, rfl⟩ := h
    exact ⟨throwing addr, (Entry.Invocation.continuation_iff (r := .throw addr)
      (fun _ => Step.throwing_stuck)).mpr rfl, rfl⟩

theorem atRest_of_hwp (h : HWP P host s f code Q) :
    AtRest P host ⟨s, f, code⟩ (fun d => ∃ o, o.Ends d.code ∧ Q d.store d.frame o) := by
  intro d run done
  rcases h.sound run with ⟨_, st⟩ | ⟨o, exit, post⟩
  · exact (done _ st).elim
  obtain ⟨b, steps, ends⟩ := normalize (P := P) (host := host) (s := d.store) (f := d.frame) exit
  rcases steps.cases_head with eq | ⟨_, st, _⟩
  · exact ⟨o, (Config.mk.inj eq).2.2.symm ▸ ends, post⟩
  · exact (done _ st).elim

theorem wp_of_total (h : TWP P host s f code Q) : Logic.Core.WP P host s f code Q := by
  have go : ∀ c, TSafe P host Q c → Logic.Core.WP P host c.store c.frame c.code Q := by
    intro c safe
    induction safe with
    | @exit d o he hq =>
      obtain ⟨b, run, ends⟩ := normalize (P := P) (host := host) (s := d.store) (f := d.frame) he
      exact ⟨_, _, b, o, run, ends, hq⟩
    | step progress _ ih =>
      obtain ⟨d, st⟩ := progress
      obtain ⟨t, g, b, o, run, ends, post⟩ := ih d st
      exact ⟨t, g, b, o, .head st run, ends, post⟩
  exact go _ h

theorem total_invoke {a : Nat} {args : List Val} {fi : FuncInst H} {fn : Func}
    {ps rs : Validation.Ty (.list .val)} (hf : s.funcs[a]? = some fi) (hc : fi.code = .wasm fn)
    (he : Validation.Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (body : TWP P host s (Frame.forCall fi.module args fn.locals) (expression fn.body)
      (bodyPostT P host rs.length {} [] Q)) :
    TSafe P host Q (invoke s a args) := by
  simp only [invoke, hf, Option.map_some, Option.getD_some]
  refine .step ⟨_, .callRefFunc trivial hf he hn hc⟩ fun d st => ?_
  rw [Step.callRef_wasm_inv_exact (r := .callRefType fi.type) trivial hf hc he hn st]
  exact TSafe.frame (TSafe.label body)

private theorem ends_result {b : List Admin} {r : Result}
    (h : (Logic.Strategy.resultOutcome r).Ends b) : b = r.toAdmin := by
  cases r <;> exact h

variable {src : Config H} {t : Store H} {g : Frame} {r : Result}

theorem exact_of_total
    (h : TSafe P host (fun u f o => u = t ∧ f = g ∧ o = Logic.Strategy.resultOutcome r) src) :
    Steps P host src ⟨t, g, r.toAdmin⟩ ∧
      AtRest P host src (fun d => d = ⟨t, g, r.toAdmin⟩) := by
  rcases src with ⟨s, f, code⟩
  change TWP P host s f code _ at h
  constructor
  · obtain ⟨_, _, _, _, run, ends, rfl, rfl, rfl⟩ := wp_of_total h
    exact ends_result ends ▸ run
  · intro d run done
    obtain ⟨_, ends, hs, hf, rfl⟩ := atRest_of_hwp h.hwp d run done
    change Config.mk d.store d.frame d.code = _
    rw [hs, hf, ends_result ends]

theorem finishes_iff_of_total
    (h : TSafe P host (fun u f o => u = t ∧ f = g ∧ o = Logic.Strategy.resultOutcome r) src)
    (d : Config H) (observed : Result) :
    Entry.Finishes P host src d observed ↔ d = ⟨t, g, r.toAdmin⟩ ∧ observed = r := by
  obtain ⟨run, only⟩ := exact_of_total h
  constructor
  · rcases d with ⟨u, f, b⟩
    rintro ⟨reached, rfl⟩
    have eq := only _ reached (fun _ => Step.result_stuck observed)
    refine ⟨eq, ?_⟩
    have codes := congrArg Config.code eq
    have decoded := congrArg SingleThreaded.Exec.codeOutcome? codes
    simpa only [SingleThreaded.Exec.BehaviourRefinement.codeOutcome?_toAdmin, Option.some.injEq]
      using decoded
  · rintro ⟨rfl, rfl⟩
    exact ⟨run, rfl⟩

end Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured
