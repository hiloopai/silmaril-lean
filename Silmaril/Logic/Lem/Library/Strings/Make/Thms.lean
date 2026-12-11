module

public import Silmaril.Logic.Lem.Library.Strings.Make.Defs
import Silmaril.Proofs.Logic.Lem.Library.Strings.Make

/-! # Byte replication by the original String.makeString binding -/

public section
namespace Silmaril.Logic.Lem.Library.Strings.Make
variable (isa : Bool)

/-- All lengths and all 256 byte values. The selection is HOL4 when
`isa = false` and Isabelle when `isa = true`. -/
theorem make_eq (n : Nat) (c : UInt8) : makeString isa n c = List.replicate n c :=
  Proofs.make_eq isa n c

theorem length (n : Nat) (c : UInt8) : (makeString isa n c).length = n := by
  rw [make_eq, List.length_replicate]

theorem offset (n i : Nat) (c : UInt8) :
    (makeString isa n c)[i]? = if i < n then some c else none := by
  rw [make_eq, List.getElem?_replicate]

theorem same_iff (n : Nat) (c d : UInt8) :
    makeString isa n c = makeString isa n d ↔ n = 0 ∨ c = d := by
  simp [make_eq]

/-- Canonical lookup and interpretation for typed HOL4 and Isabelle
observations, also preserved under further checked extensions. -/
theorem realized : (spec (linked isa).prepared.types).Realized (linked isa).development.world.frame :=
  Proofs.realized isa

end Silmaril.Logic.Lem.Library.Strings.Make
