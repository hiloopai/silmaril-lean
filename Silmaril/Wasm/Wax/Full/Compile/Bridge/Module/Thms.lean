module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Module

@[expose] public section

/-! # Wax full lowering, T7: projection and embedding of modules are exact inverses

`toCoreModule_eq_ok` makes projection and embedding exact inverses on the shared
representable domain, which `Bridge.Domain` characterizes independently. This is not an
equivalence of the whole target syntax: proposal features and `hinted` nodes in a payload
lie outside the domain. Inside it, nothing the payload records is lost by projecting it,
and nothing is invented by embedding; the table initializer form is the layout.
`Target.Metadata` and `Target.Encoding` do not cross the bridge and stay beside it.
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

theorem toCoreModule_eq_ok (t : Target.Module) (m : Wasm.Module) (l : Layout) :
    toCoreModule t = .ok (m, l) ↔ toTargetModule m l = .ok t :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.toCoreModule_eq_ok t m l

/-- Projecting an embedded module gives back the module and its layout. -/
theorem toCoreModule_toTargetModule {m : Wasm.Module} {l : Layout} {t : Target.Module}
    (h : toTargetModule m l = .ok t) : toCoreModule t = .ok (m, l) :=
  (toCoreModule_eq_ok t m l).mpr h

/-- Embedding a projected module with its layout gives back the target module. -/
theorem toTargetModule_toCoreModule {t : Target.Module} {m : Wasm.Module} {l : Layout}
    (h : toCoreModule t = .ok (m, l)) : toTargetModule m l = .ok t :=
  (toCoreModule_eq_ok t m l).mp h

/-- The embedding is injective in the module and the layout together. -/
theorem toTargetModule_injective {m m' : Wasm.Module} {l l' : Layout} {t : Target.Module}
    (h : toTargetModule m l = .ok t) (h' : toTargetModule m' l' = .ok t) : m = m' ∧ l = l' :=
  Prod.mk.inj (Except.ok.inj ((toCoreModule_toTargetModule h).symm.trans
    (toCoreModule_toTargetModule h')))

/-- `toTarget` (the plain layout) is undone by the projection. -/
theorem toCoreModule_toTarget {m : Wasm.Module} {t : Target.Module} (h : toTarget m = .ok t) :
    toCoreModule t = .ok (m, Layout.plain m) :=
  toCoreModule_toTargetModule h

end Silmaril.Wasm.Wax.Full.Bridge
