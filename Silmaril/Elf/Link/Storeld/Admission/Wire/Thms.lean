module

public import Silmaril.Elf.Link.Storeld.Admission.Wire.Defs
import Silmaril.Proofs.Elf.Link.Storeld.Admission.Wire

/-! Round trips of the shared wire fields. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Admission

open Silmaril.Formats

theorem refusal_ok {ε α : Type} (a : α) : refusal (.ok a : Except ε α) = none := rfl

theorem refusal_error {ε α : Type} (e : ε) : refusal (.error e : Except ε α) = some e := rfl

theorem refusal_eq_none {ε α : Type} {r : Except ε α} : refusal r = none ↔ ∃ a, r = .ok a := by
  cases r <;> simp [refusal]

theorem refusal_eq_some {ε α : Type} {r : Except ε α} {e : ε} : refusal r = some e ↔ r = .error e := by
  cases r <;> simp [refusal]

namespace Wire

theorem kairosTag_length : kairosTag.length = 8 := rfl

theorem chronosTag_length : chronosTag.length = 8 := rfl

theorem putU64_length (value : Nat) : (Mtc.putU64 value).length = 8 :=
  Proofs.Elf.Link.Storeld.Admission.Wire.putU64_length value

theorem getU64_putU64 {value : Nat} (fits : value < 2 ^ 64) : getU64 (Mtc.putU64 value) = value :=
  Proofs.Elf.Link.Storeld.Admission.Wire.getU64_putU64 fits

theorem ofBytes_toList (d : Mtc.Digest) : Mtc.Digest.ofBytes d.toList = d :=
  Proofs.Elf.Link.Storeld.Admission.Wire.ofBytes_toList d

theorem putRoot_length (root : Storeld.Digest) : (putRoot root).length = 32 :=
  Proofs.Elf.Link.Storeld.Admission.Wire.putRoot_length root

theorem getRoot_putRoot (root : Storeld.Digest) : getRoot (putRoot root) = root :=
  Proofs.Elf.Link.Storeld.Admission.Wire.getRoot_putRoot root

/-- The field after `pre` is `mid`. -/
theorem field_eq (pre mid post : Mtc.Bytes) :
    field (pre ++ (mid ++ post)) pre.length mid.length = mid := by
  simp [field]

end Wire

end Silmaril.Elf.Link.Storeld.Admission
