module

public import Silmaril.Wasm.Component.Reference.DirectLift.Session.Defs
import Silmaril.Proofs.Wasm.Component.Reference.DirectLift.Session

/-! # Exact finite calls to named, directly lifted functions -/

public section
namespace Silmaril.Wasm.Component.Reference.DirectLift.Session

open Component.Runtime Execution.Core Game
open Silmaril.Proofs.Wasm.Component.Reference (liftedFt)
open Numerics (Profile)

variable {P : Profile} {I : ScalarInstance} {prof : ProfileKind} {funcs : List (CFuncInst (core3P P))}
  {exports : List (String × FuncId)} {cfg mid final : Machine.Config (core3P P) Unit}
  {k : Nat} {q : Query I} {out : CallOutcome} {s : Store Nat}

/-- Check the interface once, independently of subsequent changes to the store. -/
theorem Bound.ofBoundary {shared : Store (CanonHost (core3P P))}
    (lookup : exports.lookup q.export_.name = some ⟨q.slot⟩)
    (lifted : funcs[q.slot]? = some (.lifted (I.addr q.question.1) (liftedFt q.export_) {} ⟨0⟩))
    (abi : Boundary I shared q.export_ q.args q.question) : Bound funcs exports q :=
  ⟨lookup, lifted, fun _ wf => { abi with wellFormed := wf }⟩

/-- The reference machine locks on a trap. No export can be called again. -/
theorem no_next {first next : Named} {j : Nat}
    (trap : namedCall P prof exports cfg k first mid .trap) :
    ¬ namedCall P prof exports mid j next final out :=
  Proofs.no_next trap

/-- The result and the actual shared Core store agree in both directions. -/
theorem call_iff (ready : Ready I funcs k cfg) (h : Bound funcs exports q) :
    (∃ final, namedCall P prof exports cfg k q.named final out ∧ s = storeOf final) ↔
      coreCall P I (storeOf cfg) k q s out :=
  ⟨fun ⟨_, call, same⟩ => same.symm ▸ (Proofs.read ready h call).1, Proofs.send ready h⟩

theorem ready_after (ready : Ready I funcs k cfg) (h : Bound funcs exports q)
    (call : namedCall P prof exports cfg k q.named final out) (normal : out ≠ .trap) :
    Ready I funcs (k + 1) final :=
  (Proofs.read ready h call).2 normal

variable {qs : List (Query I)} {outs : List CallOutcome}

/-- Any finite list of issued calls, up to and including the first trap.
The component runs without reinstantiation between names. -/
theorem run_iff (ready : Ready I funcs k cfg) (bound : ∀ q ∈ qs, Bound funcs exports q) :
    (∃ final, Run (namedCall P prof exports) cfg k (qs.map Query.named) final outs ∧
      s = storeOf final) ↔ Run (coreCall P I) (storeOf cfg) k qs s outs :=
  ⟨fun ⟨_, run, same⟩ => same.symm ▸ (Proofs.readRun ready bound run).1, Proofs.sendRun ready bound⟩

theorem ready_after_run (ready : Ready I funcs k cfg) (bound : ∀ q ∈ qs, Bound funcs exports q)
    (run : Run (namedCall P prof exports) cfg k (qs.map Query.named) final outs)
    (normal : .trap ∉ outs) : Ready I funcs (k + qs.length) final :=
  (Proofs.readRun ready bound run).2 normal

end Silmaril.Wasm.Component.Reference.DirectLift.Session
