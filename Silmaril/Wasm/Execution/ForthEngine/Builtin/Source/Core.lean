module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Thms
import Silmaril.Wasm.Execution.ForthEngine.Machine.Image.Thms

/-! # The actual external branch from a represented Forth state -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Source

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {b : Bounds} {ws : Words.Table} {registered ready : Bool}
  {q q' : Machine.State} {pages : Nat} {r : Result} {id : Cell}

variable (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im) (live : Step.Live im mi.pages)
  (hb : b.valid) (h : Machine.Rep im q) (hf : Machine.Fits b q)
  (ext : Step.stepPlan b im = .external id)
  (local0 : 0 < f.locals.length) (linked : Linked s f.module ws registered ready)

include hm rep live hb h hf ext local0 linked

theorem steps (run : Executes P host s f ma mi b ws ready q id t g q' pages r) :
    Steps P host ⟨s, f, expression (body b ws registered)⟩ ⟨t, g, r.toAdmin⟩ :=
  Builtin.steps hm rep live hb ((h.spNat hf).symm ▸ hf.2.1) (fetch ext) local0 linked
    ((effect_iff hb h hf).mpr ⟨q', pages, (selector_eq ext).symm ▸ run⟩)

variable (conforms : Conforms P host s f ma mi im b ws ready)
include conforms

/-- Finite outcomes, including abrupt ones, have exactly the same current
and final store in the list machine and the emitted Wasm instruction. -/
theorem steps_iff :
    Steps P host ⟨s, f, expression (body b ws registered)⟩ ⟨t, g, r.toAdmin⟩ ↔
      ∃ q' pages, Executes P host s f ma mi b ws ready q id t g q' pages r := by
  rw [Builtin.steps_iff hm rep live hb ((h.spNat hf).symm ▸ hf.2.1) (fetch ext) local0 linked conforms,
    effect_iff hb h hf, selector_eq ext]

theorem exits : ResultExits P host 1 ⟨s, f, expression (body b ws registered)⟩ :=
  Builtin.exits hm rep live hb ((h.spNat hf).symm ▸ hf.2.1) (fetch ext) local0 linked conforms

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Source
