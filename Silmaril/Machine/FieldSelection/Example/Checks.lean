module

import Silmaril.Machine.FieldSelection.Example.Thms
meta import Silmaril.Machine.FieldSelection.Example.Defs
import Lean

/-! Executable client of the normalized trace APIs. -/

namespace Silmaril.Machine.FieldSelection.Example

private def input (p : Ptr) (bytes : List UInt8) : Input where
  di _ := p
  si _ := 17
  mem := Memory.ofReader fun a =>
    if p.toNat + 8 ≤ a then bytes[a - (p.toNat + 8)]? else none

-- Null succeeds with no readable bytes. A pointer with low 32 bits zero is live.
private def live := input 0x100000000 [0x78, 0x56, 0x34, 0x12]
private def loaded : Observation := ⟨0x12345678, some ⟨0x100000008, 4⟩⟩

example : llvm.observe (input 0 []) 3 = some ⟨7, none⟩ := by decide +kernel
example : gcc.observe live 3 = some loaded := by decide +kernel
example : llvm.observe live 3 = some loaded := by decide +kernel
example : gcc.observe live 2 = none := by decide +kernel
example : llvm.observe (input 1 [0, 0, 0]) 3 = none := by decide +kernel

-- Exact end at 2^64, overrun by one, and wrapping the effective address.
example : ((gcc.observe (input 0xfffffffffffffff4 [1, 2, 3, 4]) 3).map (·.value)) =
    some 0x04030201 := by decide +kernel
example : gcc.observe (input 0xfffffffffffffff5 [1, 2, 3, 4]) 3 = none := by decide +kernel
example : llvm.observe (input 0xffffffffffffffff [1, 2, 3, 4]) 3 = none := by decide +kernel

-- The files differ even though the projection agrees.
example : ((llvm.run live 3).map fun t => t.si 3) = some 7 := by decide +kernel
example : ((gcc.run live 3).map fun t => t.si 3) = some 17 := by decide +kernel

private def stale : DAG.Plan :=
  { llvm with load.wires.copyChain := ⟨0, 0⟩ }

example : stale.observe live 3 = none := by decide +kernel
example : stale.recover? = none := by decide +kernel
example : ({ llvm with load.wires.copyValue := ⟨1, 1⟩ }).recover? = none := by decide +kernel
example : ({ llvm with fromNull := 0, fromLive := 3 }).recover? = none := by decide +kernel
example : ({ gcc with ifLive.baseDI := 98 }).recover? = none := by decide +kernel
example : ({ gcc with join.rhs := .atom (.reg 1) }).recover? = none := by decide +kernel

-- Typed record recovery is sufficient to apply the semantic theorem.
example {j : Lean.Json} {t : RTL.Plan} {r : RTL.Recipe}
    (h : decode RTL.Plan.recover? j = some (t, r)) (i : Input) (o : Observation) :
    t.observe i 3 = some o ↔ r.getter.Produces i o := by
  rw [RTL.Plan.observe_recovered (decode_sound h), Getter.run_iff]
  simp

-- Text and JSON regressions have no role in the proofs.
private def roundTrip {A B : Type} [Lean.ToJson B] [Lean.FromJson B]
    (recover : B → Option A) (plan : B) : Option (B × A) := do
  let j ← (Lean.Json.parse (Lean.toJson plan).compress).toOption
  decode recover j

#guard roundTrip DAG.Plan.recover? llvm == some (llvm, llvmRecipe)
#guard roundTrip RTL.Plan.recover? gcc == some (gcc, gccRecipe)
#guard (decode RTL.Plan.recover? ((Lean.toJson gcc).setObjVal! "volatile" true)).isNone
#guard (decode DAG.Plan.recover? (Lean.toJson stale)).isNone

run_elab do
  for decl in #[``loadSI_eq, ``diamond_run, ``Getter.run_iff, ``Getter.readable_iff,
      ``Getter.frame, ``Getter.run_congr, ``project_install, ``install_frame,
      ``recognize_sound, ``decode_sound,
      ``DAG.Recipe.run_select, ``DAG.Recipe.image_frame, ``DAG.Recipe.observe_select,
      ``DAG.Recipe.recover_select, ``DAG.Plan.select_recovered, ``DAG.Plan.observe_recovered,
      ``RTL.Recipe.run_expand, ``RTL.Recipe.observe_expand, ``RTL.Recipe.recover_expand,
      ``RTL.Plan.expand_recovered, ``RTL.Plan.observe_recovered,
      ``llvm_recovers, ``gcc_recovers, ``agree] do
    for ax in (← Lean.collectAxioms decl) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {decl}: {ax}"

end Silmaril.Machine.FieldSelection.Example
