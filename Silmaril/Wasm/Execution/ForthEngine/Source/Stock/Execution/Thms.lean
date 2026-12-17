module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Stock.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Step.Correspondence.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Stock.Execution.Body

/-! # Signed Forth primitives and the emitted Core interpreter body -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source.Stock
open Core Numerics
open Silmaril.Calculi.Forth.Concrete (Prim)

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H}
  {f g : Frame} {ma : Nat} {mi : MemInst} {im : Image} {q q' : Machine.State}
  {p : Prim} {b : Bounds} {ext : Expr} {r : Result} {st : Status}

/-- For every admissible growth decision, the emitted body can realize the signed
result and restore residency. The builtin adapter can be arbitrary. -/
theorem core_complete (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (h : Step.Resident b mi im q)
    (hb : b.valid) (hp : q.fetch = some (stock p).pair) {permit : Nat → Bool}
    (alloc : Step.Allocator P ma mi permit)
    (src : applyResult q (result b { need := Machine.space mi.pages permit } p q.data) = (q', st)) :
    ∃ out im', Step.Resident b out im' q' ∧ out.pages = max mi.pages (Memory.pagesFor q'.size) ∧
      Steps P host ⟨s, f, expression (Step.stepBody b ext)⟩
        ⟨s.setMem ma out, f, vals [.i32 st.code]⟩ ∧ (st ≠ .ok → s.setMem ma out = s) :=
  Proofs.core_complete hm h hb hp alloc src

/-- Every finite Core result comes from the signed primitive with a permitted
allocation decision. Faults preserve the store, control and both stacks. -/
theorem core_sound (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (h : Step.Resident b mi im q)
    (hb : b.valid) (hp : q.fetch = some (stock p).pair)
    (run : Steps P host ⟨s, f, expression (Step.stepBody b ext)⟩ ⟨t, g, r.toAdmin⟩) :
    ∃ permit out im' q' st, Step.Allocator P ma mi permit ∧
      applyResult q (result b { need := Machine.space mi.pages permit } p q.data) = (q', st) ∧
      Step.Resident b out im' q' ∧ out.pages = max mi.pages (Memory.pagesFor q'.size) ∧
      t = s.setMem ma out ∧ g = f ∧ r = .values [.i32 st.code] ∧
      (st ≠ .ok → t = s ∧ q' = q) :=
  Proofs.core_sound hm h hb hp run

/-- Exact fault outcomes. Even the private memory and its page count are
unchanged, so the same resident state can be used for a subsequent step. -/
theorem core_fault_iff (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (h : Step.Resident b mi im q)
    (hb : b.valid) (hp : q.fetch = some (stock p).pair) (he : st ≠ .ok) :
    Steps P host ⟨s, f, expression (Step.stepBody b ext)⟩ ⟨t, g, vals [.i32 st.code]⟩ ↔
      t = s ∧ g = f ∧ ∃ permit, Step.Allocator P ma mi permit ∧
        result b { need := Machine.space mi.pages permit } p q.data = .error st :=
  Proofs.core_fault_iff hm h hb hp he

end Silmaril.Wasm.Execution.ForthEngine.Source.Stock
