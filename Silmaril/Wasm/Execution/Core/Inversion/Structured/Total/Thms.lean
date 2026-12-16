module

public import Silmaril.Wasm.Execution.Core.Inversion.Structured.Defs
public import Silmaril.Wasm.Logic.Total.Defs
public import Silmaril.Wasm.Logic.Strategy.Defs
public import Silmaril.Wasm.Execution.Core.Entry.Defs
import Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured.Total.Endpoints

/-! # Core endpoints from every-run Hoare specifications -/

public section
namespace Silmaril.Wasm.Execution.Core.Inversion.Structured

open Logic.Hoare Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {code : List Admin} {Q : Logic.Core.Post H}

/-- Even abrupt outcomes have their canonical form at a stopped endpoint. -/
theorem atRest_of_hwp (h : HWP P host s f code Q) :
    AtRest P host ⟨s, f, code⟩ (fun d => ∃ o, o.Ends d.code ∧ Q d.store d.frame o) :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.atRest_of_hwp h

/-- A total proof supplies at least one finite Core witness, including
traps and escaping exceptions. It does not realize every outcome in Q. -/
theorem wp_of_total (h : TWP P host s f code Q) : Logic.Core.WP P host s f code Q :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.wp_of_total h

/-- Lift a total contract in the installed function’s frame to the real Core invocation. -/
theorem total_invoke {a : Nat} {args : List Val} {fi : FuncInst H} {fn : Func}
    {ps rs : Validation.Ty (.list .val)} (hf : s.funcs[a]? = some fi) (hc : fi.code = .wasm fn)
    (he : Validation.Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (body : TWP P host s (Frame.forCall fi.module args fn.locals) (expression fn.body)
      (bodyPostT P host rs.length {} [] Q)) :
    TSafe P host Q (invoke s a args) :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.total_invoke hf hc he hn body

variable {src : Config H} {t : Store H} {g : Frame} {r : Result}

/-- A singleton total postcondition identifies the exact store, frame and code
of the stopped run and supplies a run reaching them. -/
theorem exact_of_total
    (h : TSafe P host (fun u f o => u = t ∧ f = g ∧ o = Logic.Strategy.resultOutcome r) src) :
    Steps P host src ⟨t, g, r.toAdmin⟩ ∧
      AtRest P host src (fun d => d = ⟨t, g, r.toAdmin⟩) :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.exact_of_total h

/-- Exact finite entry observations, including traps and escaping exceptions. -/
theorem finishes_iff_of_total
    (h : TSafe P host (fun u f o => u = t ∧ f = g ∧ o = Logic.Strategy.resultOutcome r) src)
    (d : Config H) (observed : Result) :
    Entry.Finishes P host src d observed ↔ d = ⟨t, g, r.toAdmin⟩ ∧ observed = r :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.finishes_iff_of_total h d observed

end Silmaril.Wasm.Execution.Core.Inversion.Structured
