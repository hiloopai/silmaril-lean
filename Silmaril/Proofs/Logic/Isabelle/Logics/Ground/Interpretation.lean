module

public import Silmaril.Logic.Isabelle.Logics.Ground.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Ground

open Silmaril.Logic Silmaril.Logic.Isabelle.Logics.Ground HOLLight

universe u

variable {X : Set ℕ} {ρ : TypeValuation.{u}} {ν : FreeEnv (interpretation X) ρ}

private theorem eval_digit (b : Bool) :
    ConstEval (interpretation X) ρ (.user (digit b) []) (.arr .ind .ind)
      (fun x => ULift.up (Nat.bit b x.down)) := by
  have hw := signature_valid.lookup (digit_lookup b)
  cases b <;> exact .user rfl hw rfl (by simp)

theorem eval_numeral (n : ℕ) :
    Eval (interpretation X) ρ ν BoundEnv.empty (numeral n.bits) .ind (ULift.up n) := by
  induction n using Nat.binaryRec' with
  | zero =>
    rw [Nat.zero_bits]
    exact .const _ (.user rfl (signature_valid.lookup (c := 0) rfl) rfl (by simp))
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    exact .app (.const _ (eval_digit b)) ih

theorem realizes {J : Type} (code : J ↪ ℕ) (Y : Set J) :
    Realizes (interpretationOf.{u} code Y) (sentence code) Y := by
  intro j ρ ν π
  have h : Eval (interpretation (code '' Y)) ρ ν BoundEnv.empty
      (.app (.const (.user 3 [])) (numeral (code j).bits)) .bool
      (Carrier.ofProp (code j ∈ code '' Y)) :=
    .app (.const _ (.user rfl (signature_valid.lookup (c := 3) rfl) rfl (by simp)))
      (eval_numeral (code j))
  constructor
  · rintro ⟨b, hb, ht⟩
    have hx : Carrier.Truth (Carrier.ofProp (code j ∈ code '' Y)) := hb.unique h ▸ ht
    exact code.injective.mem_set_image.mp ((Carrier.truth_ofProp _).mp hx)
  · exact fun hj => ⟨_, h, (Carrier.truth_ofProp _).mpr ⟨j, hj, rfl⟩⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.Ground
