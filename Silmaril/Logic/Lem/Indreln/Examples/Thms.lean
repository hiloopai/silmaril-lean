module

public import Silmaril.Logic.Lem.Indreln.Examples.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Examples

/-! # Exact characterizations, including negative queries -/

public section

namespace Silmaril.Logic.Lem.Indreln.Examples

open Core

section Numerals

variable {T : TypeModel} (M : @Model T Peano.fragment)
open Peano (Carrier numeral)

/-- On numeral inputs the entire result set is a singleton, even if
different indices represent the same carrier element. -/
theorem add_numerals (a b : Nat) (z : Carrier T) :
    triple (numeral M a) (numeral M b) z ∈ add.denotes M Fin.elim0 0 ↔ numeral M (a+b) = z :=
  Proofs.add_numerals M a b z

theorem mul_numerals (a b : Nat) (z : Carrier T) :
    triple (numeral M a) (numeral M b) z ∈ mul.denotes (Compile.extend add M) Fin.elim0 0 ↔
      numeral M (a*b) = z :=
  Proofs.mul_numerals M a b z

end Numerals

section Arithmetic

attribute [local instance] Peano.types

@[simp] theorem Peano.numeral_model (a : Nat) : Peano.numeral Peano.model a = a :=
  Proofs.numeral_model a

theorem add_iff (a b c : Nat) :
    triple a b c ∈ add.denotes Peano.model Fin.elim0 0 ↔ a + b = c :=
  Proofs.add_iff a b c

theorem mul_iff (a b c : Nat) :
    triple a b c ∈ mul.denotes (Compile.extend add Peano.model) Fin.elim0 0 ↔ a * b = c :=
  Proofs.mul_iff a b c

/-- The new Core global is a curried Boolean function of three arguments. -/
theorem core_add_iff (a b c : Nat) :
    Compile.extend add Peano.model _ (Sum.inr (Symbol.rel 0)) Fin.elim0 a b c = true ↔ a + b = c :=
  (Compile.eval_declaration Peano.model Fin.elim0 add 0 (triple a b c)).trans (add_iff a b c)

/-- The HOL query uses the declared Peano type and the previously generated
addition primitive. Its meaning is independent of the quantifier slot. -/
theorem hol_mul_iff (a b c : Nat) (Q : Model ⟨Compile.Quantifier⟩)
    (ν : @HOL.FreeEnv _ (Core.ToHOL.families (Compile.language withAdd) Fin.elim0)) :
    @HOL.Eval _ _ (Core.ToHOL.families _ Fin.elim0)
      (Core.ToHOL.primitives (ToHOL.model (Compile.extend add Peano.model) Q) Fin.elim0)
      _ _ ν (Core.ToHOL.env (Γ := (peanos 3).types) _ Fin.elim0 (triple a b c))
      (ToHOL.query mul mulCall).tm .boolTy true ↔ a * b = c :=
  (ToHOL.eval_query_iff (Compile.extend add Peano.model) Q Fin.elim0 ν mul mulCall
    (triple a b c)).trans (Proofs.mulCall_iff a b c)

end Arithmetic

variable {T : TypeModel}

theorem even_iff (x : Nat) :
    (fun _ => x) ∈ even.denotes Data.model Fin.elim0 0 ↔ x % 2 = 0 :=
  Proofs.even_iff x

theorem parity_iff (i : Fin 2) (x : Nat) :
    (fun _ => x) ∈ parity.denotes Data.model Fin.elim0 i ↔ x % 2 = i.val :=
  Proofs.parity_iff i x

/-- Only diagonal entries can be generated, even after transitive closure. -/
theorem tc_iff (δ : TyEnv 1) (r : (δ 0).carrier → (δ 0).carrier → Bool) (x y : (δ 0).carrier) :
    tcArgs r x y ∈ tc.denotes Data.model δ 0 ↔ x = y ∧ r x x = true :=
  Proofs.tc_iff δ r x y

/-- Both generated HOL predicates recover the appropriate residue for every input. -/
theorem hol_parity_iff (i : Fin 2) (x : Nat)
    (ν : @HOL.FreeEnv _ (Core.ToHOL.families (Compile.language Data.fragment) Fin.elim0)) :
    @HOL.Eval _ _ (Core.ToHOL.families _ Fin.elim0) (Core.ToHOL.primitives (Compile.model Data.model) Fin.elim0)
      _ _ ν (Core.ToHOL.env (Γ := (nats 1).types) _ Fin.elim0 (fun _ => x))
      (ToHOL.query parity (atNat i (.var 0 : Expr 1))).tm .boolTy true ↔ x % 2 = i.val :=
  (ToHOL.eval_query_iff Data.model Compile.quantifierModel Fin.elim0 ν parity
    (atNat i (.var 0 : Expr 1)) (fun _ => x)).trans (parity_iff i x)

example : ¬ Silmaril.Semantics.Domain.Admissible {X | even.Closed Data.model Fin.elim0 X} :=
  fun h => (even.admissible_iff Data.model Fin.elim0).mp h
    (zeroRule 0) (by simp [even]) (fun i => i.elim0) rfl

example : ¬ WellFormed parity.names [zeroRule 0] := by decide
example : ¬ WellFormed even.names [zeroRule 0, zeroRule 0] := by decide
example : ¬ WellFormed (fun _ => "same") parity.rules := by decide

end Silmaril.Logic.Lem.Indreln.Examples
