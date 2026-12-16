module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Session.Exec
public import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Session.Batches
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Session.Exec

/-! # Exact behavior of checked Core setup batches -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source.Session

open ForthEngine.Session (Reply Transition Exact)
open ForthEngine.Session.Engine (Cmd named)

variable {S T : Type} {f : Transition S Cmd Reply} {g : Transition T Cmd Reply}
variable {R : S → T → Prop} {s t u : S} {cs : List Cmd} {out : Outcome}

theorem Submitted.ready_iff : Submitted f s cs t .ready ↔
    ForthEngine.Session.Run f s cs t (List.replicate cs.length ack) :=
  Proofs.ready

/-- No later requests were issued. The first remaining command produced
the returned reply, so its effects, if any, are present at t. -/
theorem Submitted.stopped_iff {reply : Reply} {pending : List Cmd} :
    Submitted f s cs t (.stopped reply pending) ↔
      ∃ xs q qs u, cs = xs ++ pending ∧ pending = q :: qs ∧
        Submitted f s xs u .ready ∧ f u q t reply ∧ reply ≠ ack :=
  Proofs.stopped

theorem Submitted.append {xs ys : List Cmd} (pass : Submitted f s xs u .ready)
    (rest : Submitted f u ys t out) : Submitted f s (xs ++ ys) t out :=
  Proofs.join pass rest

/-- Transfer the same outcome, including the pending suffix and raw first
failure, to and from the represented engine. -/
theorem submitted_exact (h : Exact f g R) : Exact (Submitted f) (Submitted g) R :=
  ⟨Proofs.transfer (f := f) (g := g) h.forward,
   Proofs.transfer (f := g) (g := f) (R := fun t s => R s t) h.backward⟩

open Core SingleThreaded SingleThreaded.Det
variable {H : Type} {o : GrowOracle} {mi : ModuleInst} {x y : Store H} {n k : Nat}

theorem setup?_mono (h : setup? o n mi x cs = some (y, out)) (le : n ≤ k) :
    setup? o k mi x cs = some (y, out) :=
  Proofs.setupMono h le

/-- Every computed result is an actual named session. Conversely every
finite host-free session has one sufficient budget per invocation. -/
theorem setup_iff (hs : StoreOk x) :
    Submitted (named (profile o) noHost mi) x cs y out ↔
      ∃ n, setup? o n mi x cs = some (y, out) :=
  ⟨Proofs.complete hs, fun ⟨_, h⟩ => Proofs.sound hs h⟩

end Silmaril.Wasm.Execution.ForthEngine.Source.Session
