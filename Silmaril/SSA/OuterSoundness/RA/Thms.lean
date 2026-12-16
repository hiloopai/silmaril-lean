module

public import Silmaril.SSA.OuterSoundness.RA.Threads
public import Silmaril.SSA.OuterSoundness.RA.Examples
import Silmaril.Proofs.SSA.OuterSoundness.RA.Value

/-!
# Neel Krishnaswami's typed concurrent equations under release/acquire

See `docs/projects/compilers/ssa-outer-soundness-ra.md` for the
observation boundary and `NOTICES/KrishnaswamiSSA` for provenance.
-/

public section

namespace SSA.OuterSoundness.RA

open Nom SepAlg RAModelBridge
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

/-- Initialize the private words and transfer the finite observations.
For preexisting word histories use `Agreement.spin` directly. -/
theorem Agreement.encode {root : A} {c d : Config A X} (eq : Agreement root c d) :
    ¬ Spin.Faults root (Spin.encode c) ∧ ¬ Spin.Faults root (Spin.encode d) ∧
      ∀ o, SpinReturns root (Spin.encode c) o ↔ SpinReturns root (Spin.encode d) o :=
  Agreement.spin (by rwa [Spin.decode_encode, Spin.decode_encode])

/-- From any well-formed RA history the serialized writer has an execution
returning 1, and every execution that exits returns 1. -/
theorem serial_value (root : A) {m : Memory A} (hw : m.WF) :
    let c := startAt root (serial1.den PUnit.unit) m
    (∃ B d, Exits root c B (Val.num 1) d) ∧ ∀ B x d, Exits root c B x d → x = Val.num 1 :=
  Proofs.serial_value root hw

end SSA.OuterSoundness.RA
