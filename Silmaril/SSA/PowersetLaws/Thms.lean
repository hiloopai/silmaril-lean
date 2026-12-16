module

public import Silmaril.SSA.PowersetLaws.Defs
public import Silmaril.SSA.PowersetLaws.Heap
import Silmaril.Proofs.SSA.PowersetLaws.Search

/-!
# Π⁰₂-hardness for a fixed integer interpretation

New proof for Neel Krishnaswami's *ssa-v2*, `lab-assertions-ideas` §6.3.
See NOTICES/KrishnaswamiSSA. Negative inputs use the same test as zero.
The equivalence compares all integer inputs and all heap extensions.
-/

public section

namespace Silmaril.SSA.PowersetLaws

open _root_.SSA AssertionPowerset
open Nat.Partrec (Code)

theorem halts {n : ℕ} {x : ℤ} (h : ((Denumerable.ofNat Code n).eval x.toNat).Dom) :
    integers.spec.run (search n) (.unit, x) .unit = ret .unit :=
  Proofs.halts h

theorem diverges {n : ℕ} {x : ℤ} (h : ¬ ((Denumerable.ofNat Code n).eval x.toNat).Dom) :
    integers.spec.run (search n) (.unit, x) .unit = ⊥ :=
  Proofs.diverges h

/-- Jump and search agree exactly for total machine codes. -/
theorem valid_iff (n : ℕ) : Valid n ↔ ∀ i, ((Denumerable.ofNat Code n).eval i).Dom :=
  Proofs.valid_iff n

theorem valid_encode (c : Code) : Valid (Encodable.encode c) ↔ AssertionCompleteness.Always c := by
  rw [valid_iff, Denumerable.ofNat_encode, AssertionCompleteness.always_iff]

/-- Many-one hardness with a single unary numeral as the equation index.
This is a lower bound for a fixed effective interpretation. -/
theorem pi2_hard (r : ℕ × ℕ → ℕ → Bool) (hr : Computable₂ r) :
    (fun x => ∀ n, ∃ k, r (x, n) k = true) ≤₀ Valid :=
  (AssertionCompleteness.always_pi2_hard r hr).trans
    ⟨Encodable.encode, Computable.encode, fun c => (valid_encode c).symm⟩

/-- Bare and framed validity coincide here because both tests admit every
initial heap and the other endpoint is a heap-preserving jump. -/
theorem valid_iff_bare (n : ℕ) : Valid n ↔ BareValid n :=
  Proofs.valid_iff_bare n

theorem bare_pi2_hard (r : ℕ × ℕ → ℕ → Bool) (hr : Computable₂ r) :
    (fun x => ∀ n, ∃ k, r (x, n) k = true) ≤₀ BareValid :=
  (pi2_hard r hr).trans ⟨id, Computable.id, valid_iff_bare⟩

end Silmaril.SSA.PowersetLaws
