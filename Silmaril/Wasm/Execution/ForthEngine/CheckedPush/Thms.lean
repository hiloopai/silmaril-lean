module

public import Silmaril.Wasm.Execution.ForthEngine.CheckedPush.Spec
public import Silmaril.Wasm.Execution.ForthEngine.Session.Exec
public import Silmaril.Wasm.Execution.Core.Inversion.Structured.Defs
public import Silmaril.Wasm.Logic.Strategy.Defs
public import Silmaril.Wasm.Binary.Core.DecodeSound
public import Silmaril.Wasm.Validation.Check.Validate
import Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush.Body
import Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush.Module

/-! # From exact Core bytes to repeated calls of a bounded push -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.CheckedPush

open Core Core.Inversion.Structured Numerics Logic.Words Logic.Hoare

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {s : Store H} {mi : ModuleInst} {ma : Nat} {mt : MemoryType} {B : ByteArray} {limit v : Cell}

theorem decode_eq : Binary.Core.decode? bytes = some fixture :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.decode_eq

theorem encodes : Binary.Core.Encodes bytes.data.toList fixture := Binary.Core.decode?_sound decode_eq

theorem validate_eq : Validation.validate? fixture = some interface :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.validate_eq

theorem valid : Validation.ModuleOk fixture interface := Validation.validate?_sound validate_eq

/-- The closed module allocates one memory, requires no imports and has no pending start code. -/
theorem instantiate : Instantiate P host {} fixture [] ⟨resident initial, ⟨[], modInst⟩, []⟩ :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.instantiate

/-- The checked Core initializer also returns this instance. -/
theorem start_eq (o : SingleThreaded.GrowOracle) :
    Execution.ForthFunctions.start? o 16 (⟨{}, fixture, []⟩ : Entry.ModuleInput H) =
      some ⟨resident initial, modInst⟩ :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.start_eq o

/-- Validation, well-formed stores and readiness after empty start code. -/
theorem loaded : Session.Loaded P host ⟨{}, fixture, []⟩ ⟨resident initial, modInst⟩ :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.loaded

theorem initial_rep : represents initial (resident initial : Store H) :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.initial_rep

/-- Read back the two new words and preserve every disjoint word. -/
theorem pushed_spec (header : 8 ≤ B.size) (bound : limit ≤ maxSlots)
    (accept : (depth B).toNat < limit.toNat) (room : slot B + 4 ≤ B.size) :
    (pushed B v).size = B.size ∧ (depth (pushed B v)).toNat = (depth B).toNat + 1 ∧
    wd (pushed B v) (slot B) = v ∧
    ∀ a, (8 ≤ a ∨ a + 4 ≤ 4) → (slot B + 4 ≤ a ∨ a + 4 ≤ slot B) →
      wd (pushed B v) a = wd B a :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.pushed_spec header bound accept room

theorem after_bindings (hm : MemAt s mi ma mt B) :
    (after s ma mt B limit v).funcs = s.funcs ∧
      MemAt (after s ma mt B limit v) mi ma mt
        (if (depth B).toNat < limit.toNat ∧ slot B + 4 ≤ B.size then pushed B v else B) :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.after_bindings hm

/-- A witness and classification of every finite non-stepping endpoint. -/
theorem push_body (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size)
    (bound : limit ≤ maxSlots) :
    let src := Config.mk s (fr mi [limit, v]) (expression push.body)
    let dst := Config.mk (after s ma mt B limit v) (fr mi [limit, v]) (result B limit).toAdmin
    Steps P host src dst ∧ AtRest P host src (fun d => d = dst) :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.push_body hm header bound

/-- Every run is safe and terminates at the specified outcome. -/
theorem total {a : Nat} (hf : s.funcs[a]? = some ⟨signature, mi, .wasm push⟩)
    (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size) (bound : limit ≤ maxSlots) :
    TSafe P host (fun t g o => t = after s ma mt B limit v ∧ g = {} ∧
      o = Logic.Strategy.resultOutcome (result B limit))
      (invoke s a [.i32 limit, .i32 v]) :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.total hf hm header bound

theorem not_diverges {a : Nat} (hf : s.funcs[a]? = some ⟨signature, mi, .wasm push⟩)
    (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size) (bound : limit ≤ maxSlots) :
    ¬ Diverges P host (invoke s a [.i32 limit, .i32 v]) :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.not_diverges hf hm header bound

/-- Exact entry outcomes for any installed copy. Physical exhaustion traps
before either write. Logical refusal returns a status without attempting a write. -/
theorem invoke_iff {a : Nat} (hf : s.funcs[a]? = some ⟨signature, mi, .wasm push⟩)
    (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size)
    (bound : limit ≤ maxSlots)
    (dest : Config H) (r : Result) :
    Entry.Finishes P host (invoke s a [.i32 limit, .i32 v]) dest r ↔
      dest = ⟨after s ma mt B limit v, {}, (result B limit).toAdmin⟩ ∧
        r = result B limit :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.invoke_iff hf hm header bound dest r

/-- One request in the resident instance, including the state for the next request. -/
theorem exact_calls :
    Session.Exact transition (fun s q => Session.Call P host modInst s (request q)) represents :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.exact_calls

/-- Exact answer lists and final stores from the initialized instance for
arbitrary finite sequences of bounded requests. -/
theorem runs_iff (qs : List Query) (t : Store H) (answers : List Session.Reply) :
    Session.Run (Session.Call P host modInst) (resident initial) (qs.map request) t answers ↔
      ∃ B, Session.Run transition initial qs B answers ∧ t = resident B :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.runs_iff qs t answers

/-- Equivalence with the checked runner for any oracle, with a common
sufficient per-call fuel for the finite sequence. -/
theorem checked_iff (o : SingleThreaded.GrowOracle) (qs : List Query)
    (t : Store H) (answers : List Session.Reply) :
    (∃ fuel, Session.run? o fuel modInst (resident initial) (qs.map request) = some (t, answers)) ↔
      ∃ B, Session.Run transition initial qs B answers ∧ t = resident B :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.checked_iff o qs t answers

/-- One instance can answer any finite list of bounded requests, even after a trap. -/
theorem checked_total (o : SingleThreaded.GrowOracle) (qs : List Query) :
    ∃ (fuel : Nat) (t : Store H) (answers : List Session.Reply),
      Session.run? o fuel modInst (resident initial) (qs.map request) = some (t, answers) :=
  Proofs.Wasm.Execution.ForthEngine.CheckedPush.checked_total o qs

end Silmaril.Wasm.Execution.ForthEngine.CheckedPush
