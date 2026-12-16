module

public import Silmaril.Wasm.Execution.ForthEngine.CheckedPush.Spec
public import Silmaril.Wasm.Execution.ForthEngine.Session.Exec
public import Silmaril.Wasm.Binary.Core.DecodeSound
public import Silmaril.Wasm.Validation.Check.Validate
import Silmaril.Wasm.Verify.Kernel.Defs
import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
import Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush.Body

public section
namespace Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Numerics
  Silmaril.Wasm.Execution.ForthEngine Silmaril.Wasm.Execution.ForthEngine.CheckedPush

variable {H : Type} {P : Profile} {host : HostSemantics H}

theorem decode_eq : Binary.Core.decode? bytes = some fixture := by kernel_rfl

theorem validate_eq : Validation.validate? fixture = some interface := by kernel_rfl

theorem instantiate : Instantiate P host {} fixture [] ⟨resident initial, ⟨[], modInst⟩, []⟩ := by
  refine ⟨⟨_, [], Validation.validate?_sound validate_eq, .nil⟩, by simp [fixture], ?_⟩
  exact ⟨_, _, _, _, _, _, _, [], [], [], _, .nil, .nil, .nil, rfl, rfl⟩

theorem start_eq (o : SingleThreaded.GrowOracle) :
    Execution.ForthFunctions.start? o 16 (⟨{}, fixture, []⟩ : Entry.ModuleInput H) =
      some ⟨resident initial, modInst⟩ := by kernel_rfl

theorem loaded : Session.Loaded P host ⟨{}, fixture, []⟩ ⟨resident initial, modInst⟩ := by
  have hs : StoreOk ({} : Store H) := by constructor <;> simp
  have check := Session.Loaded.of_start hs (start_eq (H := H) SingleThreaded.neverFail)
  exact ⟨hs, check.valid, ⟨_, _, instantiate, ⟨.refl, rfl⟩, rfl⟩, check.after⟩

theorem initial_rep : represents initial (resident initial : Store H) :=
  ⟨by simp [initial, ByteArray.size], rfl⟩

private theorem admitted (B : ByteArray) (q : Query) :
    Session.Admitted modInst (resident B : Store H) (request q) 0 :=
  ⟨rfl, _, _, _, rfl, expands, .cons (.num _) (.cons (.num _) .nil)⟩

private theorem resident_after (B : ByteArray) (q : Query) :
    after (resident B : Store H) 0 memory B q.1 q.2 = resident (update B q) := by
  unfold after update
  split <;> rfl

private theorem update_size (B : ByteArray) (q : Query) (h : 8 ≤ B.size) :
    (update B q).size = B.size := by
  unfold update
  split
  · rename_i hw
    exact (pushed_spec h q.1.property hw.1 hw.2).1
  · rfl

private theorem call_iff (B : ByteArray) (q : Query) (h : 8 ≤ B.size)
    (t : Store H) (reply : Session.Reply) :
    Session.Call P host modInst (resident B) (request q) t reply ↔
      t = resident (update B q) ∧ reply = .done (result B q.1) := by
  rw [Session.Call.admitted_iff (admitted B q)]
  have hr := invoke_iff (P := P) (host := host) (s := resident B) (a := 0) (mi := modInst)
    (mt := memory) (ma := 0) (v := q.2) rfl ⟨rfl, rfl⟩ h q.1.property
  simp only [request, hr, resident_after]
  simp

theorem exact_calls :
    Session.Exact transition (fun s q => Session.Call P host modInst s (request q)) represents := by
  constructor
  · rintro B s q bs r ⟨h, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨_, (call_iff B q h _ _).mpr ⟨rfl, rfl⟩, (update_size B q h).symm ▸ h, rfl⟩
  · rintro B s q t r ⟨h, rfl⟩ call
    obtain ⟨rfl, rfl⟩ := (call_iff B q h _ _).mp call
    exact ⟨update B q, ⟨rfl, rfl⟩, (update_size B q h).symm ▸ h, rfl⟩

theorem runs_iff (qs : List Query) (t : Store H) (answers : List Session.Reply) :
    Session.Run (Session.Call P host modInst) (resident initial) (qs.map request) t answers ↔
      ∃ B, Session.Run transition initial qs B answers ∧ t = resident B := by
  rw [← Session.Run.map_iff request]
  have both := (exact_calls (P := P) (host := host)).runs
  constructor
  · intro h
    obtain ⟨B, run, _, eq⟩ := both.backward initial_rep h
    exact ⟨B, run, eq⟩
  · rintro ⟨B, h, rfl⟩
    obtain ⟨_, run, _, rfl⟩ := both.forward initial_rep h
    exact run

theorem checked_iff (o : SingleThreaded.GrowOracle) (qs : List Query)
    (t : Store H) (answers : List Session.Reply) :
    (∃ fuel, Session.run? o fuel modInst (resident initial) (qs.map request) = some (t, answers)) ↔
      ∃ B, Session.Run transition initial qs B answers ∧ t = resident B := by
  rw [← Session.run_iff (loaded (P := SingleThreaded.profile o)
    (host := SingleThreaded.Det.noHost)).after]
  exact runs_iff qs t answers

theorem checked_total (o : SingleThreaded.GrowOracle) (qs : List Query) :
    ∃ (fuel : Nat) (t : Store H) (answers : List Session.Reply),
      Session.run? o fuel modInst (resident initial) (qs.map request) = some (t, answers) := by
  have go (B : ByteArray) : ∃ bs rs, Session.Run transition B qs bs rs := by
    induction qs generalizing B with
    | nil => exact ⟨_, [], .nil _⟩
    | cons q qs ih =>
      obtain ⟨bs, rs, run⟩ := ih (update B q)
      exact ⟨bs, .done (result B q.1) :: rs, .cons ⟨rfl, rfl⟩ run⟩
  obtain ⟨bs, rs, run⟩ := go initial
  obtain ⟨fuel, done⟩ := (checked_iff o qs (resident bs : Store H) rs).mpr ⟨_, run, rfl⟩
  exact ⟨fuel, _, rs, done⟩

end Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush
