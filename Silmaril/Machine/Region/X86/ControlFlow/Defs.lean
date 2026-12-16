module

public import Silmaril.SSA.ControlFlow.Regions.Defs
public import Silmaril.Machine.Region.X86.CFG.View.Defs
public import Silmaril.Machine.Region.X86.Defs

/-! Optional adapters for the unmodified byte CFG rows used by the ELF
Explorer and the Ext transition system with its designated return address. -/

@[expose] public section
namespace Silmaril.Machine.Region.X86.ControlFlow
open Silmaril.SSA.ControlFlow
open Silmaril.Semantics.Region

instance : RegionParser CFG.Row Nat where
  view := ⟨⟨fun r => ⟨r.Edge⟩⟩, CFG.Row.entry, fun r => r.flat.internal, fun r => r.flat.exits⟩
  valid := CFG.Row.Valid

instance : BlockSemantics Interface Silmaril.X86.MState Nat Empty Silmaril.X86.Ext.Outcome :=
  ⟨fun i => system i.returnAddress⟩

end Silmaril.Machine.Region.X86.ControlFlow
