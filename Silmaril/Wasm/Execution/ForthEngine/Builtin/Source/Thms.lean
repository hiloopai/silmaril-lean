module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Relation
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Source.Effect
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Source.Post

/-! # Exact correspondence of the open list-machine and image semantics for imported words -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Source

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {b : Bounds} {ws : Words.Table} {registered ready : Bool}
  {q q' : Machine.State} {pages : Nat} {r : Result} {id : Cell}

theorem selector_eq (ext : Step.stepPlan b im = .external id) : selector im = id :=
  (Proofs.external ext).1

theorem fetch (ext : Step.stepPlan b im = .external id) :
    (im (.hdr .pc)).toNat < (im (.hdr .len)).toNat :=
  (Proofs.external ext).2

/-- Characterization in the list machine's full one-step semantics. -/
theorem transition_iff (h : Machine.Rep im q) (hf : Machine.Fits b q)
    (ext : Step.stepPlan b im = .external id) :
    Executes P host s f ma mi b ws ready q id t g q' pages r ↔
      ∃ out sig, Step.Reserve P ma mi (requested b ws ready q id) out ∧
        Machine.Transition b (fun _ => arity ws ready) (Provider P host ma (out.getD mi) q)
          (fun _ => out.isSome) ⟨q, mi.pages, (s, f)⟩ ⟨q', pages, (t, g)⟩ sig ∧
        result sig = r :=
  Proofs.transition_iff h hf ext

/-- Both directions retain the exact final store, frame and Core result. -/
theorem effect_iff (hb : b.valid) (h : Machine.Rep im q) (hf : Machine.Fits b q) :
    Effect P host s f ma mi im b ws ready t g r ↔
      ∃ q' pages, Executes P host s f ma mi b ws ready q (selector im) t g q' pages r :=
  ⟨Proofs.executes hb h hf, fun ⟨_, _, run⟩ => Proofs.effect hb h hf run⟩

/-- After preflight accepts, every correctly sized return can be written.
No additional byte-store success assumption is needed of the provider. -/
theorem write_total {out : Option MemInst} {req : Machine.Request} {ys : List Cell}
    (hb : b.valid) (h : Machine.Rep im q) (hf : Machine.Fits b q)
    (rep : Memory.Rep mi im) (live : Step.Live im mi.pages)
    (reserve : Step.Reserve P ma mi (requested b ws ready q id) out)
    (pre : Machine.preflight b (env ws ready mi out) q id = .ok req)
    (len : ys.length = req.outputs) :
    ∃ next m, out = some next ∧ written q req.args ys next = some m :=
  Proofs.write_total hb h hf rep live reserve pre len

/-- An interpreter error, trap or throw does not consume the arguments or
advance the PC. Interpreter errors additionally leave the entire store intact. -/
theorem Executes.failed (run : Executes P host s f ma mi b ws ready q id t g q' pages r)
    (h : r ≠ .values [.i32 0]) : q' = q ∧ g = f ∧ (∀ vs, r = .values vs → t = s) :=
  Proofs.failed run h

/-- Every finite outcome leaves a representation for the next command. -/
theorem Executes.preserves (run : Executes P host s f ma mi b ws ready q id t g q' pages r)
    (hb : b.valid) (h : Machine.Rep im q) (hf : Machine.Fits b q)
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im) (live : Step.Live im mi.pages)
    (link : Linked s f.module ws registered ready) :
    Post b ws registered ready s f ma mi t g q' pages :=
  Proofs.preserves hb h hf hm rep live link run

/-! ## Constructing executions from actual provider calls -/

theorem of_values {next : MemInst} {req : Machine.Request} {ys : List Cell}
    (hb : b.valid) (h : Machine.Rep im q) (hf : Machine.Fits b q)
    (rep : Memory.Rep mi im) (live : Step.Live im mi.pages)
    (reserve : Step.Reserve P ma mi (requested b ws ready q id) (some next))
    (pre : Machine.preflight b (env ws ready mi (some next)) q id = .ok req)
    (run : returns P host (s.setMem ma next) f req.id req.args t (.values (Words.operands ys)))
    (len : ys.length = req.outputs) :
    ∃ m, Executes P host s f ma mi b ws ready q id (t.setMem ma m) (Write.applyFrame f ys)
      (Machine.commit q req ys.reverse) ((Machine.Action.external req).pagesAfter mi.pages)
      (.values [.i32 0]) :=
  Proofs.of_values hb h hf rep live reserve pre run len

theorem of_trap {next : MemInst} {req : Machine.Request}
    (reserve : Step.Reserve P ma mi (requested b ws ready q id) (some next))
    (pre : Machine.preflight b (env ws ready mi (some next)) q id = .ok req)
    (run : returns P host (s.setMem ma next) f req.id req.args t .trap) :
    Executes P host s f ma mi b ws ready q id t f q
      ((Machine.Action.external req).pagesAfter mi.pages) .trap := by
  refine ⟨_, .trap, reserve, ?_, rfl⟩
  simp only [Machine.dispatch, pre]
  exact .trap (.trap run)

theorem of_thrown {next : MemInst} {req : Machine.Request} {a : Nat}
    (reserve : Step.Reserve P ma mi (requested b ws ready q id) (some next))
    (pre : Machine.preflight b (env ws ready mi (some next)) q id = .ok req)
    (run : returns P host (s.setMem ma next) f req.id req.args t (.throw a)) :
    Executes P host s f ma mi b ws ready q id t f q
      ((Machine.Action.external req).pagesAfter mi.pages) (.throw a) := by
  refine ⟨_, .thrown a, reserve, ?_, rfl⟩
  simp only [Machine.dispatch, pre]
  exact .thrown (.thrown run)

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Source
