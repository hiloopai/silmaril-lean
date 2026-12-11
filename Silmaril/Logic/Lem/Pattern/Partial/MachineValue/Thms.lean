module

public import Silmaril.Logic.Lem.Pattern.Partial.MachineValue.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Partial.MachineValue

/-! # Defined inputs and logical completion of the linked machine operations -/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.MachineValue
variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

/-- There are distinct misses of the outer and inner constructor tests. -/
theorem misses_exist :
    ∃ x y, x ≠ y ∧ x ∉ Set.range (concrete t ok) ∧ y ∉ Set.range (concrete t ok) :=
  Proofs.misses_exist t ok

theorem concrete_injective : Function.Injective (concrete t ok) :=
  Proofs.concrete_injective t ok

/-- The original unary arm, on the entire carrier of the declared word type. -/
theorem unop_concrete (op : W t ok → W t ok) (i : W t ok) :
    unop t ok op (concrete t ok i) = concrete t ok (op i) :=
  Proofs.unop_concrete t ok op i

/-- The choice on all other inputs is specific to the point policy. -/
theorem unop_miss (op : W t ok → W t ok) (x : V t ok) (h : x ∉ Set.range (concrete t ok)) :
    unop t ok op x = point t ok :=
  Proofs.unop_miss t ok op x h

variable (A : HOL.Pointed) (k : A.carrier) (op : W t ok → W t ok → W t ok)

/-- The unused tag is universally quantified. The order of the two
arguments matters even when their types coincide. -/
theorem binop_concrete (i j : W t ok) :
    binop t ok A k op (concrete t ok i) (concrete t ok j) = concrete t ok (op i j) :=
  Proofs.binop_concrete t ok A k op i j

theorem binop_miss (x y : V t ok) (h : x ∉ Set.range (concrete t ok) ∨ y ∉ Set.range (concrete t ok)) :
    binop t ok A k op x y = point t ok :=
  Proofs.binop_miss t ok A k op x y h

theorem flexible_injective : Function.Injective (flexible t ok) :=
  Proofs.flexible_injective t ok

/-- The two substitution laws below exhaust the linked value carrier. -/
theorem determined_iff (x : V t ok) : isDetermined t ok x = true ↔ x ∉ Set.range (flexible t ok) :=
  Proofs.determined_iff t ok x

theorem concrete_determined (i : W t ok) : isDetermined t ok (concrete t ok i) = true :=
  Proofs.concrete_determined t ok i

variable (m : Nat → Option (V t ok))

/-- Rigid values, including symbolic constants, are fixed. -/
theorem subst_determined (x : V t ok) (h : isDetermined t ok x = true) : substVar t ok m x = x :=
  Proofs.subst_determined t ok m x h

/-- The guard and lookup read the same table. A binding is substituted
once, even when the result is itself flexible. -/
theorem subst_flexible (i : Nat) :
    substVar t ok m (flexible t ok i) = (m i).getD (flexible t ok i) :=
  Proofs.subst_flexible t ok m i

end Silmaril.Logic.Lem.Pattern.Partial.MachineValue
