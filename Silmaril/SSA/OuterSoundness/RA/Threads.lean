module

public import Silmaril.SSA.OuterSoundness.RA.Equations
public import Silmaril.SSA.OuterSoundness.RA.Programs

import Silmaril.Proofs.SSA.OuterSoundness.RA.Threads

/-!
# Serializing the writing child of Neel Krishnaswami's first concurrent example

The typings below adapt `lean/SSA/Std/Example.lean` and `Std/EqExample.lean`
at the pin. The serial typing, equation and RA comparison are new.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.OuterSoundness.RA

open Nom SepAlg Ref SSA.Std RAModelBridge
open scoped ProdAlg

noncomputable section
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The inlined program is typed in both modes at the original postcondition. -/
theorem serial1_der (μ : Mode) :
    ∃ ε, CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ exitType1 serial1 (Ref.obsA (thr 𝔸) [] ⊤ ∅) ε) :=
  Proofs.serial1_der μ

/-- Apply the typed fork-join law underneath the allocation. -/
theorem serial1_eq : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
    (.eqReg true exitType1 prog1 serial1 (Ref.obsA (thr 𝔸) [] ⊤ ∅)) :=
  Proofs.serial1_eq

variable (root : 𝔸) {m : Memory 𝔸}

/-- All table outcomes agree, including in heaps with nontrivial RA histories. -/
theorem serialize (hw : m.WF) :
    Agreement root (startAt root (prog1.den PUnit.unit) m)
      (startAt root (serial1.den PUnit.unit) m) :=
  closed serial1_eq (Entry.empty root hw) ⟨rfl, rfl⟩

theorem serial_total (hw : m.WF) :
    Total root (startAt root (serial1.den PUnit.unit) m) m.heap (Machine.plus (exitPostT post1)) := by
  obtain ⟨_, ht⟩ := serial1_der (𝔸 := 𝔸) .tot
  exact total ht (Entry.empty root hw) ⟨rfl, rfl⟩

end
end SSA.OuterSoundness.RA
