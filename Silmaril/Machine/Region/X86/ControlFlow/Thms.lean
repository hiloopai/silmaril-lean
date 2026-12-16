module

public import Silmaril.Machine.Region.X86.ControlFlow.Defs
public import Silmaril.Machine.Region.X86.CFG.View.Thms
public import Silmaril.Machine.Region.X86.CFG.Semantic.Thms
public import Silmaril.SSA.ControlFlow.Regions.Thms

public section
namespace Silmaril.Machine.Region.X86.ControlFlow
open Silmaril.SSA.ControlFlow
open Silmaril.Semantics.Region

theorem flat_eq (r : CFG.Row) : RegionParser.flat r = r.flat := rfl

theorem closed_exits {r : CFG.Row} (ok : r.Valid) : RegionParser.ClosedExits r :=
  fun a b edge outside => (CFG.exits_iff ok b).mpr ⟨⟨a, edge⟩, outside⟩

/-- Use the actual retirement theorem. The caller has to justify that
steps staying inside the window preserve its executable byte mapping. -/
theorem tracks {r : CFG.Row} (ok : r.Valid) (i : Interface) (I : Silmaril.X86.MState → Prop)
    (loaded : ∀ s, I s → r.code.LoadedIn s.memory)
    (keep : ∀ s t, I s → r.Support s.core.rip.toNat →
      (system i.returnAddress).step s [] t → r.Support t.core.rip.toNat → I t) :
    RegionParser.Tracks r (BlockSemantics.system i) I := by
  rintro s es t inv src ⟨rfl, step⟩
  exact ⟨CFG.retirement_edge ok (loaded s inv) src ⟨rfl, step⟩, keep s t inv src ⟨rfl, step⟩⟩

end Silmaril.Machine.Region.X86.ControlFlow
