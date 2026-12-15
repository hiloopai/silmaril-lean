module

public import Silmaril.Wasm.Component.ForthEngine.Session.Link
public import Silmaril.Wasm.Component.ForthEngine.Binary.Thms
public import Silmaril.Wasm.Component.ForthEngine.Interface.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
import Silmaril.Proofs.Wasm.Component.ForthEngine.Session
import Silmaril.Proofs.Wasm.Component.ForthEngine.Session.Reports

/-! # Correctness of the deployed engine's canonical interface -/

public section
namespace Silmaril.Wasm.ForthEngineComponent

open Component Component.Reference Component.Reference.DirectLift
open Execution.Core Numerics

variable {ws : Execution.ForthEngine.Words.Table} {registered : Bool} {m : Wasm.Module}
  {args : Root.Args} {P : Profile} {prof : ProfileKind} {xs : List (Input registered)}
  {outs : List CallOutcome} {t : Store Nat} {core bytes : ByteArray}

theorem Link.store_ok (d : Link ws registered m args) : StoreOk d.store :=
  Proofs.store_ok d

/-- Sound and complete for finite sessions on one engine instance, at any
profile. Both the reply list and the resulting shared store are observed. -/
theorem executes_iff (hw : wrap ws registered core = .ok bytes)
    (hm : Wasm.Binary.Core.decode? core = some m) (d : Link ws registered m args) :
    Executes P prof bytes args xs t outs ↔
      ∃ rs, Execution.ForthEngine.Session.Run (coreStep P d.inst) d.store xs t rs ∧
        Observations xs rs outs :=
  Proofs.executes_iff hw hm d

/-- At a fixed growth oracle every finite Component observation can be
reproduced with sufficient Core fuel per call, and conversely. This
fuel belongs to the checking harness, independently of Forth's `run`. -/
theorem executes_iff_run? {o : SingleThreaded.GrowOracle}
    (hw : wrap ws registered core = .ok bytes) (hm : Wasm.Binary.Core.decode? core = some m)
    (d : Link ws registered m args) :
    Executes (SingleThreaded.profile o) prof bytes args xs t outs ↔
      ∃ rs fuel, Execution.ForthEngine.Session.run? o fuel d.inst d.store (xs.map Input.request) =
        some (t, rs) ∧ Observations xs rs outs :=
  Proofs.executes_iff_run? hw hm d

/-- Lift a Core representation theorem to the Component. An abstract
machine retains the raw replies, so provider traps and numeric statuses
remain distinguishable. Postconditions may inspect private state. -/
theorem transfer (hw : wrap ws registered core = .ok bytes)
    (hm : Wasm.Binary.Core.decode? core = some m) (d : Link ws registered m args)
    {S : Type} {step : Execution.ForthEngine.Session.Transition S (Input registered)
      Execution.ForthEngine.Session.Reply} {R : S → Store Nat → Prop}
    (compares : Execution.ForthEngine.Session.Exact step (coreStep P d.inst) R)
    {u : S} (start : R u d.store) {A : S → Prop} {B : Store Nat → Prop}
    (agrees : ∀ {v t}, R v t → (A v ↔ B t)) :
    (∃ t, Executes P prof bytes args xs t outs ∧ B t) ↔
      ∃ v rs, Execution.ForthEngine.Session.Run step u xs v rs ∧ Observations xs rs outs ∧ A v :=
  Proofs.transfer hw hm d compares start agrees

theorem reports_status (e : Method) (h : e.result = .s32) (x : BitVec 32) (out : CallOutcome) :
    Reports e.export_ out (.values [.i32 x]) ↔ out = .resolved (some [.int .s32 x.toInt]) :=
  Proofs.reports_status e h x out

theorem reports_index (e : Method) (h : e.result = .u32) (x : BitVec 32) (out : CallOutcome) :
    Reports e.export_ out (.values [.i32 x]) ↔ out = .resolved (some [.int .u32 x.toNat]) :=
  Proofs.reports_index e h x out

theorem reports_peek (x : BitVec 64) (out : CallOutcome) :
    Reports (Method.call .peek).export_ out (.values [.i64 x]) ↔
      out = .resolved (some [.int .s64 x.toInt]) :=
  Proofs.reports_peek x out

theorem reports_abrupt (e : Method) {r : Result} (fault : r = .trap ∨ ∃ tag, r = .throw tag)
    (out : CallOutcome) : Reports e.export_ out r ↔ out = .trap := by
  rcases fault with rfl | ⟨_, rfl⟩ <;> cases out <;> simp [Reports]

end Silmaril.Wasm.ForthEngineComponent
