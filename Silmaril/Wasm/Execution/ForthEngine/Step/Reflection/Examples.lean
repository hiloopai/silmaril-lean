module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Reflection.Examples

/-! # Boundary cases of resident Forth command reflection -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Reflection

open Core

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H} {s t : Store H}
  {f g : Frame} {ma : Nat} {mi : MemInst} {im : Image} {i v : Cell} {r : Result}
  (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)

include hm hr

/-- A full first page, with room under the declared maximum. From the same
store a push can refuse without writing or grow one page and commit. The
spec profile permits both outcomes and no other finite result. -/
theorem push_boundary (hp : mi.pages = 1) (cap : Memory.CanGrow mi 1) (sp : im (.hdr .sp) = 4095)
    (ha : f.locals.take 1 = [some (.i32 v)]) :
    ∃ out : MemInst, out.pages = 2 ∧
      Memory.Rep out ((im.put (.slot .data 4095) v).put (.hdr .sp) 4096) ∧
      ∀ t g (r : Result),
        Steps (.spec false {}) host ⟨s, f, expression (pushBody .growing)⟩ ⟨t, g, r.toAdmin⟩ ↔
          g = f ∧ ((t = s ∧ r = .values [.i32 (-7)]) ∨
            (t = s.setMem ma out ∧ r = .values [.i32 0])) :=
  Proofs.push_boundary hm hr hp cap sp ha

-- A missing index is an ordinary i64 result. The data lane need not fit at that index.
example (live : Live im mi.pages) (ha : f.locals.take 1 = [some (.i32 i)])
    (missing : (im (.hdr .sp)).toNat ≤ i.toNat) :
    Steps P host ⟨s, f, expression peekBody⟩ ⟨t, g, r.toAdmin⟩ ↔
      t = s ∧ g = f ∧ r = .values [.i64 (-1)] := by
  rw [peek_iff hm hr live ha, (peek_refused_iff im i).mpr missing]

-- All-ones as a valid cell is different from the missing-index sentinel.
example (live : Live im mi.pages) (ha : f.locals.take 1 = [some (.i32 0)])
    (one : im (.hdr .sp) = 1) (top : im (.slot .data 0) = -1) :
    Steps P host ⟨s, f, expression peekBody⟩ ⟨t, g, r.toAdmin⟩ ↔
      t = s ∧ g = f ∧ r = .values [.i64 0xffffffff] := by
  rw [peek_iff hm hr live ha, peekValue, one]
  rw [ite_eq_left (by decide), show (1 : Cell) - 1 - 0 = 0 by decide, top]
  rfl

-- A selected builtin passes through the actual final store, scratch frame and
-- result. In particular, this applies to a trap or throw after a store change.
example {b : Bounds} {ext : Expr} (live : Live im mi.pages) (hb : b.valid)
    (plan : stepPlan b im = .external i) (hx : ResultExits P host 1 ⟨s, f, expression ext⟩) :
    Steps P host ⟨s, f, expression (stepBody b ext)⟩ ⟨t, g, r.toAdmin⟩ ↔
      Steps P host ⟨s, f, expression ext⟩ ⟨t, g, r.toAdmin⟩ := by
  rw [step_iff hm hr live hb (fun _ _ => hx), plan]
  refine ⟨fun h => ?_, Denotes.external⟩
  cases h with | external run => exact run | ordinary eff => cases eff

-- An out-of-range PC faults before fetching or calling any adapter.
example {b : Bounds} {ext : Expr} (live : Live im mi.pages) (hb : b.valid)
    (past : (im (.hdr .len)).toNat ≤ (im (.hdr .pc)).toNat) :
    Steps P host ⟨s, f, expression (Basic.step.body b ext)⟩ ⟨t, g, r.toAdmin⟩ ↔
      t = s ∧ g = f ∧ r = .values [.i32 (-1)] :=
  Proofs.bad_pc hm hr live hb past

end Silmaril.Wasm.Execution.ForthEngine.Step.Reflection
