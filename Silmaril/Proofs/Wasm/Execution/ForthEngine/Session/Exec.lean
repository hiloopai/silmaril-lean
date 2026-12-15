module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Exec
public import Silmaril.Wasm.Execution.ForthEngine.Session.Thms
import Silmaril.Wasm.Execution.ForthFunctions.Thms
import Silmaril.Wasm.Behaviour.Refinement.Interpreter

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Proofs

open Core Numerics SingleThreaded SingleThreaded.Det
open Exec.InvokeRun Exec.BehaviourRefinement
variable {H : Type} {mi : ModuleInst} {s t : Store H} {o : GrowOracle}
  {q : Request} {a n k : Nat} {r : Reply} {qs : List Request} {rs : List Reply}
  {P : Profile} {host : HostSemantics H}

theorem loaded_of_start {input : Entry.ModuleInput H} {ready : Entry.Ready H}
    (hs : StoreOk input.store) (h : ForthFunctions.start? o n input = some ready) :
    Loaded (profile o) noHost input ready := by
  obtain ⟨valid, init, after⟩ := ForthFunctions.start?_sound hs h
  exact ⟨hs, valid, init, after⟩

theorem address_iff (hs : StoreOk s) : address? mi s q = some a ↔ Admitted mi s q a := by
  constructor
  · simp only [address?, bind, Option.bind_eq_some_iff]
    rintro ⟨sig, resolved, ok⟩
    split at ok
    · rename_i hv
      cases ok
      obtain ⟨exported, fi, ps, rs, hf, he, hp, _⟩ := ForthFunctions.resolve?_iff.mp resolved
      exact ⟨exported, fi, ps, rs, hf, he, hp ▸ valsOk?_sound hv⟩
    · cases ok
  · rintro ⟨exported, fi, ps, rs, hf, he, hv⟩
    have resolved : ForthFunctions.resolve? mi s q.name = some ⟨a, ps.toList, rs.toList⟩ :=
      ForthFunctions.resolve?_iff.mpr ⟨exported, fi, ps, rs, hf, he, rfl, rfl⟩
    simp [address?, resolved, valsOk?_complete hs hv]

theorem preserves (hh : HostOk host) (hs : StoreOk s) (h : Call P host mi s q t r) :
    StoreOk t ∧ Extend s t := by
  cases h with
  | reject _ => exact ⟨hs, Extend.refl hs⟩
  | @invoke a final res ha run =>
    obtain ⟨lookup, fi, ps, rs, hf, he, hv⟩ := ha
    have ok : ForthFunctions.Admits mi q.name ⟨q.args.reverse, ⟨s, none⟩⟩
        ⟨⟨a, ps.toList, rs.toList⟩, q.args, []⟩ :=
      ⟨⟨lookup, fi, ps, rs, hf, he, rfl, rfl⟩, (List.append_nil _).symm, hv⟩
    obtain ⟨ht, ext, _⟩ := ForthFunctions.invocation_typed hh hs ok run
    exact ⟨ht, ext⟩

theorem preserves_noHost (hs : StoreOk s) (h : Call P noHost mi s q t r) :
    StoreOk t ∧ Extend s t := by
  apply preserves (P := P) (mi := mi) (q := q) (r := r) divHost_ok hs
  cases h with
  | reject bad => exact .reject bad
  | invoke ha run => exact .invoke ha ⟨Exec.EndToEnd.Steps.of_noHost divHost run.1, run.2⟩

theorem run_preserves_noHost (hs : StoreOk s) (h : Run (Call P noHost mi) s qs t rs) :
    StoreOk t ∧ Extend s t := by
  induction h with
  | nil => exact ⟨hs, Extend.refl hs⟩
  | cons h _ ih =>
    obtain ⟨ht, ext⟩ := preserves_noHost hs h
    obtain ⟨hu, ext'⟩ := ih ht
    exact ⟨hu, ext.trans ext'⟩

theorem call_sound (hs : StoreOk s) (h : call? o n mi s q = some (t, r)) :
    Call (profile o) noHost mi s q t r := by
  unfold call? at h
  split at h
  · rename_i bad
    cases h
    refine .reject ?_
    rintro ⟨_, ok⟩
    rw [(address_iff hs).mpr ok] at bad
    cases bad
  · rename_i addr ha
    split at h
    · rename_i final res hr
      cases h
      have ok := (address_iff hs).mp ha
      obtain ⟨steps, _, code⟩ := runInvoke?_steps_nf hs ok.2 hr
      exact .invoke ok ⟨steps, code⟩
    · cases h

theorem call_complete (hs : StoreOk s) (h : Call (profile o) noHost mi s q t r) :
    ∃ n, call? o n mi s q = some (t, r) := by
  cases h with
  | reject bad =>
    cases ha : address? mi s q with
    | none => exact ⟨0, by simp [call?, ha]⟩
    | some a => exact (bad ⟨a, (address_iff hs).mp ha⟩).elim
  | invoke ok run =>
    obtain ⟨n, hn⟩ := runInvoke?_complete hs ok.2 run.1
      (fun _ => not_step_of_terminal ⟨_, run.2⟩)
    exact ⟨n, by simp [call?, (address_iff hs).mpr ok, hn, outcome?_eq_some_of_code run.2]⟩

theorem call_mono (h : call? o n mi s q = some (t, r)) (le : n ≤ k) :
    call? o k mi s q = some (t, r) := by
  unfold call? at *
  split at h
  · rename_i bad
    simpa [bad] using h
  · rename_i addr ha
    split at h
    · rename_i final res hr
      simpa [ha, runInvoke?_mono hr le] using h
    · cases h

theorem run_sound (hs : StoreOk s) (h : run? o n mi s qs = some (t, rs)) :
    Run (Call (profile o) noHost mi) s qs t rs := by
  induction qs generalizing s rs with
  | nil => cases h; exact .nil _
  | cons q qs ih =>
    simp only [run?, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨u, r⟩, head, ⟨v, rest⟩, tail, eq⟩ := h
    cases eq
    have step := call_sound hs head
    exact .cons step (ih (preserves_noHost hs step).1 tail)

theorem run_mono (h : run? o n mi s qs = some (t, rs)) (le : n ≤ k) :
    run? o k mi s qs = some (t, rs) := by
  induction qs generalizing s rs with
  | nil => exact h
  | cons q qs ih =>
    simp only [run?, bind, Option.bind_eq_some_iff] at *
    obtain ⟨⟨u, r⟩, head, ⟨v, rest⟩, tail, eq⟩ := h
    cases eq
    exact ⟨_, call_mono head le, _, ih tail, rfl⟩

theorem run_complete (hs : StoreOk s) (h : Run (Call (profile o) noHost mi) s qs t rs) :
    ∃ n, run? o n mi s qs = some (t, rs) := by
  induction h with
  | nil => exact ⟨0, rfl⟩
  | cons step _ ih =>
    obtain ⟨n, hn⟩ := call_complete hs step
    obtain ⟨k, hk⟩ := ih (preserves_noHost hs step).1
    exact ⟨max n k, by simp [run?, call_mono hn (Nat.le_max_left n k),
      run_mono hk (Nat.le_max_right n k)]⟩

theorem trace_sound {input : Entry.ModuleInput H} (hs : StoreOk input.store)
    (h : trace? o n k input qs = some rs) :
    ∃ ready t, Loaded (profile o) noHost input ready ∧
      Run (Call (profile o) noHost ready.instance_) ready.store qs t rs := by
  simp only [trace?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨ready, start, ⟨t, rs'⟩, ran, eq⟩ := h
  cases eq
  have load := loaded_of_start hs start
  exact ⟨ready, t, load, run_sound load.after ran⟩

end Silmaril.Wasm.Execution.ForthEngine.Session.Proofs
