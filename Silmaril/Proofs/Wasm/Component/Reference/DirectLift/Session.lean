module

public import Silmaril.Wasm.Component.Reference.DirectLift.Session.Defs
import Silmaril.Proofs.Wasm.Component.Reference.DirectLift.Readback
import Silmaril.Proofs.Wasm.Component.Reference.DirectLift.Forward

/-! # Threading the actual component configuration through direct lifts -/

public section
namespace Silmaril.Wasm.Component.Reference.DirectLift.Session.Proofs

open Engine Component.Runtime Execution.Core Game SingleThreaded
open Silmaril.Proofs.Wasm.Component.Reference (Store.mapH liftedFt)
open Silmaril.Proofs.Wasm.Component.Reference.DirectLift (readback forward report_unique)
open Numerics (Profile)

variable {P : Profile} {I : ScalarInstance} {prof : ProfileKind} {funcs : List (CFuncInst (core3P P))}
  {exports : List (String × FuncId)} {cfg mid final : Machine.Config (core3P P) Unit}
  {k : Nat} {q : Query I} {out : CallOutcome} {s : Store Nat}

theorem no_next {first next : Named} {j : Nat}
    (trap : namedCall P prof exports cfg k first mid .trap)
    (later : namedCall P prof exports mid j next final out) : False := by
  obtain ⟨_, _, _, _, _, _, locked⟩ := trap
  obtain ⟨_, _, _, steps, _⟩ := later
  obtain ⟨_, invoke, _⟩ := Machine.Steps.cons_iff.mp steps
  exact Bool.noConfusion ((Machine.Step.host_ready invoke).2.1.symm.trans locked)

theorem read (ready : Ready I funcs k cfg) (h : Bound funcs exports q)
    (call : namedCall P prof exports cfg k q.named final out) :
    coreCall P I (storeOf cfg) k q (storeOf final) out ∧
      (out ≠ .trap → Ready I funcs (k + 1) final) := by
  obtain ⟨cs, ι, g, rfl, wf, threads, fresh⟩ := ready
  obtain ⟨f, named, call⟩ := call
  cases Option.some.inj (h.lookup.symm.trans named)
  obtain ⟨⟨core, r, _, finished, _, reports, same, _⟩, again⟩ :=
    readback (h.abi cs wf) threads fresh ⟨_, h.lookup, h.lifted, call⟩
  exact ⟨⟨core, r, finished, reports, same.symm⟩, again⟩

theorem send (ready : Ready I funcs k cfg) (h : Bound funcs exports q)
    (call : coreCall P I (storeOf cfg) k q s out) :
    ∃ final, namedCall P prof exports cfg k q.named final out ∧ s = storeOf final := by
  obtain ⟨cs, ι, g, rfl, wf, threads, fresh⟩ := ready
  obtain ⟨c, r, finished, reports, rfl⟩ := call
  obtain ⟨final, out', call, report, same⟩ :=
    forward (prof := prof) (h.abi cs wf) threads fresh h.lifted finished
  cases report_unique reports report
  exact ⟨final, ⟨_, h.lookup, call⟩, same⟩

variable {qs : List (Query I)} {outs : List CallOutcome}

theorem sendRun (ready : Ready I funcs k cfg) (bound : ∀ q ∈ qs, Bound funcs exports q)
    (run : Run (coreCall P I) (storeOf cfg) k qs s outs) :
    ∃ final, Run (namedCall P prof exports) cfg k (qs.map Query.named) final outs ∧
      s = storeOf final := by
  induction qs generalizing cfg k outs with
  | nil => cases run; exact ⟨_, .nil _ _, rfl⟩
  | cons q qs ih =>
    have h := bound q List.mem_cons_self
    cases run with
    | ret step rest =>
      obtain ⟨m, call, rfl⟩ := send (prof := prof) ready h step
      have next := (read ready h call).2 (by simp)
      obtain ⟨final, tail, same⟩ := ih next (fun a ha => bound a (List.mem_cons_of_mem _ ha)) rest
      exact ⟨final, .ret call tail, same⟩
    | trap step =>
      obtain ⟨m, call, same⟩ := send (prof := prof) ready h step
      exact ⟨m, .trap call, same⟩

theorem readRun (ready : Ready I funcs k cfg) (bound : ∀ q ∈ qs, Bound funcs exports q)
    (run : Run (namedCall P prof exports) cfg k (qs.map Query.named) final outs) :
    Run (coreCall P I) (storeOf cfg) k qs (storeOf final) outs ∧
      (.trap ∉ outs → Ready I funcs (k + qs.length) final) := by
  generalize he : qs.map Query.named = names at run
  induction run generalizing qs with
  | nil =>
    cases List.map_eq_nil_iff.mp he
    exact ⟨.nil _ _, fun _ => ready⟩
  | ret call rest ih =>
    cases qs with
    | nil => cases he
    | cons q qs =>
      obtain ⟨rfl, tailEq⟩ := List.cons.inj he
      obtain ⟨step, next⟩ := read ready (bound q List.mem_cons_self) call
      obtain ⟨tail, last⟩ := ih (next (by simp)) (fun a ha => bound a (List.mem_cons_of_mem _ ha)) tailEq
      refine ⟨.ret step tail, fun good => ?_⟩
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using
        last (fun bad => good (List.mem_cons_of_mem _ bad))
  | trap call =>
    cases qs with
    | nil => cases he
    | cons q qs =>
      obtain ⟨rfl, tailEq⟩ := List.cons.inj he
      cases List.map_eq_nil_iff.mp tailEq
      exact ⟨.trap (read ready (bound q List.mem_cons_self) call).1, fun bad => (bad List.mem_cons_self).elim⟩

end Silmaril.Wasm.Component.Reference.DirectLift.Session.Proofs
