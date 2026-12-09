module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Domain.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Domain

@[expose] public section

/-! # Wax full lowering, T7: the projection's domain is the independent predicate

`inCore`/`inCoreModule` (`Domain.Defs`) are stated without the projection: by proposal
features, hints, the Wax encoder's opcode tables and value ranges. These theorems show
they are exactly where the projection succeeds. With `Bridge.Module.Thms` this makes the
embedding and projection **exact inverses on the shared representable domain**. That
domain is the target modules satisfying `inCoreModule`, paired with Core modules and
layouts. Outside it, the projection names the obstacle (`NonRep`). This is not an
equivalence of the whole target syntax with Core syntax: proposal features, and `hinted`
nodes in a payload, have no Core counterpart. (Hints belong in `Target.Metadata`, beside
the bridge.)
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

theorem exists_toCoreInstr (t : Target.BInstr) :
    (∃ i, toCoreInstr t = .ok i) ↔ inCore t = true :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.exists_toCoreInstr t

theorem exists_toCoreInstrs (l : List Target.BInstr) :
    (∃ is, toCoreInstrs l = .ok is) ↔ inCoreList l = true :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.exists_toCoreInstrs l

theorem exists_toCoreModule (t : Target.Module) :
    (∃ m l, toCoreModule t = .ok (m, l)) ↔ inCoreModule t = true :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.exists_toCoreModule t

/-- **Exact inverse, target side.** A representable target module is the embedding of
exactly one Core module and layout. -/
theorem exactInverse_target {t : Target.Module} (h : inCoreModule t = true) :
    ∃ m l, toCoreModule t = .ok (m, l) ∧ toTargetModule m l = .ok t ∧
      ∀ m' l', toTargetModule m' l' = .ok t → m' = m ∧ l' = l := by
  obtain ⟨m, l, hp⟩ := (exists_toCoreModule t).mpr h
  have he := toTargetModule_toCoreModule hp
  exact ⟨m, l, hp, he, fun m' l' h' => toTargetModule_injective h' he⟩

/-- **Exact inverse, Core side.** Every embedding lands in the representable domain and
projects back to the module and layout it came from. -/
theorem exactInverse_core {m : Wasm.Module} {l : Layout} {t : Target.Module}
    (h : toTargetModule m l = .ok t) :
    inCoreModule t = true ∧ toCoreModule t = .ok (m, l) :=
  have hp := toCoreModule_toTargetModule h
  ⟨(exists_toCoreModule t).mp ⟨m, l, hp⟩, hp⟩

/-- Instructions: exact inverse on `inCore`. -/
theorem exactInverse_instr {t : Target.BInstr} (h : inCore t = true) :
    ∃ i, toCoreInstr t = .ok i ∧ toTargetInstr i = .ok t := by
  obtain ⟨i, hi⟩ := (exists_toCoreInstr t).mpr h
  exact ⟨i, hi, (toCoreInstr_eq_ok t i).mp hi⟩

end Silmaril.Wasm.Wax.Full.Bridge
