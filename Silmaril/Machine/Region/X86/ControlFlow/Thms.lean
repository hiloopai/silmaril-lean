module

public import Silmaril.Machine.Region.X86.ControlFlow.Defs
public import Silmaril.Machine.Region.X86.CFG.View.Thms
public import Silmaril.Machine.Region.X86.CFG.Semantic.Thms
public import Silmaril.SSA.ControlFlow.Regions.Thms
import Silmaril.Proofs.Machine.Region.X86.ControlFlow

public section
namespace Silmaril.Machine.Region.X86.ControlFlow
open Silmaril.SSA.ControlFlow
open Silmaril.Semantics.Region
open Silmaril.X86 (Word MState)
open Silmaril.X86.Decompile (Decoded)

/-- For one listed direct instruction the machine retires exactly
when its decoded operation succeeds with the specified state. -/
theorem step_iff_exec {r : CFG.Row} (ok : r.Valid) {s t : MState}
    (loaded : r.code.LoadedIn s.memory) {d : Decoded} (mem : d ∈ r.listing)
    (pc : s.core.rip.toNat = d.addr) (ret : Word) :
    (system ret).step s [] t ↔ Silmaril.X86.Ext.exec d.instr s.core s.memory = .ok t.core t.memory :=
  Silmaril.Proofs.Machine.Region.X86.ControlFlow.step_iff_exec ok loaded mem pc ret

theorem deterministic (ret : Word) : DeterministicSteps (system ret) where
  unique a b := ⟨a.1.trans b.1.symm, Silmaril.X86.Ext.Outcome.retired.inj (a.2.symm.trans b.2)⟩
  noHalt a h := h.2 _ (h.1.symm.trans a.2)

theorem flat_eq (r : CFG.Row) : RegionParser.flat r = r.flat := rfl

theorem closed_exits {r : CFG.Row} (ok : r.Valid) : RegionParser.ClosedExits r :=
  fun a b edge outside => (CFG.exits_iff ok b).mpr ⟨⟨a, edge⟩, outside⟩

/-- Use the actual retirement theorem. The caller has to justify that
steps staying inside the window preserve its executable byte mapping. -/
theorem tracks {r : CFG.Row} (ok : r.Valid) (i : Interface) (I : MState → Prop)
    (loaded : ∀ s, I s → r.code.LoadedIn s.memory)
    (keep : ∀ s t, I s → r.Support s.core.rip.toNat →
      (system i.returnAddress).step s [] t → r.Support t.core.rip.toNat → I t) :
    RegionParser.Tracks r (BlockSemantics.system i) I := by
  rintro s es t inv src ⟨rfl, step⟩
  exact ⟨CFG.retirement_edge ok (loaded s inv) src ⟨rfl, step⟩, keep s t inv src ⟨rfl, step⟩⟩

end Silmaril.Machine.Region.X86.ControlFlow
