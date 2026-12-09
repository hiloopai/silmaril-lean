module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms
public import Silmaril.Wasm.Validation.Check.Validate

@[expose] public section

/-! # Wax full lowering, T7: the certified Core validator on target modules

A target module in the Core subset is validated by projecting it (`toCoreModule`) and
running the repository's sound validator `Validation.validate?` on the Core module. This
file does not reimplement validation: it composes the projection with the certified
checker, so a target module accepted here has a Core meaning that satisfies Core 3.0
`ModuleValid`. Target modules outside the Core subset (stack switching, threads, custom
descriptors, …) are the extension validator's job (track T5); here they are rejected by
the projection.
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

/-- Validate the Core projection of a target module. -/
def validateCore? (t : Target.Module) : Option Validation.CModuleType :=
  match toCoreModule t with
  | .ok (m, _) => Validation.validate? m
  | .error _ => none

/-- Soundness: an accepted target module projects to a valid Core module. -/
theorem validateCore?_sound {t : Target.Module} (h : (validateCore? t).isSome) :
    ∃ m l, toCoreModule t = .ok (m, l) ∧ Validation.ModuleValid m := by
  unfold validateCore? at h
  split at h <;> [exact ⟨_, _, ‹_›, Validation.validate_sound h⟩; simp at h]

/-- Validation commutes with the embedding: a Core module embedded with any layout is
accepted exactly when the certified validator accepts it. -/
theorem validateCore?_toTargetModule {m : Wasm.Module} {l : Layout} {t : Target.Module}
    (h : toTargetModule m l = .ok t) : validateCore? t = Validation.validate? m := by
  simp [validateCore?, (toCoreModule_eq_ok t m l).mpr h]

end Silmaril.Wasm.Wax.Full.Bridge
