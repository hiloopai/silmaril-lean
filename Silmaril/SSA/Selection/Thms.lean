module

public import Silmaril.SSA.Selection.Defs
public import Silmaril.SSA.ControlFlow.Thms
import Silmaril.Proofs.SSA.Selection.Lower

public section
namespace Silmaril.SSA.Selection
variable {B C : Type}

/-- Pointwise equality of block effects gives identical labeled drivers,
including undefined steps, back edges and the complete successor store. -/
theorem CFG.driver_lower (f : B → C) (src : B → Regs → Option Regs)
    (dst : C → Regs → Option Regs) (eq : ∀ b s, dst (f b) s = src b s) (g : CFG B) :
    CFG.driver dst (CFG.lower f g) = CFG.driver src g :=
  Proofs.SSA.Selection.driver_lower f src dst eq g

theorem CFG.valid_lower (f : B → C) (src : B → Bool) (dst : C → Bool)
    (eq : ∀ b, dst (f b) = src b) (g : CFG B) :
    CFG.valid dst (CFG.lower f g) = CFG.valid src g := by
  simp [CFG.valid, CFG.lower, List.all_map, Function.comp_def, eq]

/-- Successful ingestion implies whole-graph admission and agreement with
the original JSON value under Lean's JSON comparison. -/
theorem Profile.decode_valid [Lean.ToJson B] [Lean.FromJson B] (p : Profile B)
    {j : Lean.Json} {g : CFG B} (h : p.decode j = .ok g) :
    CFG.valid p.check g = true ∧ (p.encode g == j) = true :=
  Proofs.SSA.Selection.decode_valid p h

end Silmaril.SSA.Selection
