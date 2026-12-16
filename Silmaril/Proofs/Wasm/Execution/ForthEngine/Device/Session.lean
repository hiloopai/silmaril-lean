module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Execution
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.ForthEngine.Device.Bytes.Thms
import Silmaril.Wasm.Execution.ForthEngine.Device.Memory.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.Contract
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.Invoke
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.State
import Silmaril.Wasm.Execution.ForthEngine.Device.Instance.Thms
import Silmaril.Wasm.Execution.ForthEngine.Session.Thms
import Silmaril.Wasm.Execution.ForthEngine.Words.Thms

/-! # Session adequacy from single invocations -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {vm : ModuleInst}
  {s t : Store H} {n base addr : Nat} {d : State} {rs : List Session.Reply}

theorem named_iff (live : Live n base addr s d) (q : Call) {r : Session.Reply} :
    named P host base addr s q t r ↔ t = post n addr s q ∧ r = reply (step n d q).2 := by
  have ok : Session.Admitted (modInst base addr) s q.request (base + q.word.index) :=
    ⟨export_eq base addr q.word, invoke_ok live q⟩
  constructor
  · intro h
    obtain ⟨_, _, run, rfl, rfl⟩ := (Session.Call.admitted_iff ok).mp h
    obtain ⟨rfl, rfl⟩ := (finishes_iff live q).mp run
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact Session.Call.of_steps ok (invoke_steps live q)

theorem exact_calls (P : Profile) (host : HostSemantics H) (n base addr : Nat) :
    Session.Exact (transition n) (named P host base addr) (fun d s => Live n base addr s d) := by
  constructor
  · rintro d s q d' r live ⟨rfl, rfl⟩
    exact ⟨_, (named_iff live q).mpr ⟨rfl, rfl⟩, post_live live q⟩
  · intro d s q t r live h
    obtain ⟨rfl, rfl⟩ := (named_iff live q).mp h
    exact ⟨_, ⟨rfl, rfl⟩, post_live live q⟩

theorem executes_iff (live : Live n base addr s d) (qs : List Call) :
    Session.Run (Session.Call P host (modInst base addr)) s (qs.map Call.request) t rs ↔
      t = posts n addr s qs ∧ rs = (session n d qs).2.map reply := by
  rw [← Session.Run.map_iff Call.request]
  induction qs generalizing s d rs with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact .nil _
  | cons q qs ih =>
    constructor
    · intro h
      cases h with
      | cons head tail =>
        obtain ⟨rfl, rfl⟩ := (named_iff live q).mp head
        obtain ⟨ht, hr⟩ := (ih (post_live live q)).mp tail
        exact ⟨ht, congrArg (List.cons _) hr⟩
    · rintro ⟨ht, rfl⟩
      exact .cons ((named_iff live q).mpr ⟨rfl, rfl⟩)
        ((ih (post_live live q)).mpr ⟨ht, rfl⟩)

theorem posts_live (live : Live n base addr s d) (qs : List Call) :
    Live n base addr (posts n addr s qs) (session n d qs).1 := by
  induction qs generalizing s d with
  | nil => exact live
  | cons q qs ih => exact ih (post_live live q)

theorem posts_preserve (disjoint : addr ∉ vm.mems) (qs : List Call) :
    Words.Preserves vm s (posts n addr s qs) := by
  induction qs generalizing s with
  | nil => exact .refl _ _
  | cons q qs ih => exact (preserves q disjoint).trans ih

theorem initial_live (hn : valid n) (s : Store H) :
    Live n s.funcs.length s.mems.length (initStore n s) State.zero :=
  ⟨Device.installed n s, _, Device.mem_init n s, Memory.Rep.initial hn rfl (Device.memory_min hn)⟩

theorem bytes_session_iff {bs : ByteArray} (h : emit n = .ok bs) (qs : List Call) :
    (∃ m inst, Binary.Core.decode? bs = some m ∧ Entry.ReadyAfter P host ⟨s, m, []⟩ inst ∧
      Session.Run (Session.Call P host inst.instance_) inst.store (qs.map Call.request) t rs) ↔
      t = posts n s.mems.length (initStore n s) qs ∧ rs = (session n State.zero qs).2.map reply := by
  have hn := (emit_sound h).1
  have he := executes_iff (P := P) (host := host) (t := t) (rs := rs) (initial_live hn s) qs
  constructor
  · rintro ⟨m, inst, hm, hr, run⟩
    cases Option.some.inj ((decode_emit h).symm.trans hm)
    cases (Device.ready_iff hn).mp hr
    exact he.mp run
  · intro out
    exact ⟨_, _, decode_emit h, Device.ready P host hn s, he.mpr out⟩

end Silmaril.Wasm.Execution.ForthEngine.Device.Proofs
