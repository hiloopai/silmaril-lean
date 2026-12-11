module

public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Defs
public import Silmaril.Logic.Lem.Indreln.Examples.Thms
public import Silmaril.Logic.Lem.Indreln.Generation.Thms

public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Proofs

open Core Generation

attribute [local instance] Peano.types

theorem addition_eq (a b : Nat) : (addition a b).1 = a + b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Nat.succ ih

theorem multiplication_eq (a b : Nat) : (multiplication a b).1 = a * b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (addition (multiplication a b).1 a).1 = _
    rw [addition_eq, ih, Nat.mul_succ]

theorem runtime_eq : runtime = Compile.extend add Peano.model := by
  funext s c δ
  cases c with
  | inl _ => rfl
  | inr sym =>
    cases sym with
    | rel i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have hd : δ = Fin.elim0 := funext fun j => j.elim0
      subst δ
      funext a b c
      change Nat at a b c
      apply Bool.eq_iff_iff.mpr
      change ((addition a b).1 == (show Nat from c)) = true ↔ _
      rw [beq_iff_eq, addition_eq]
      exact (core_add_iff a b c).symm

private theorem triple_ext {x y : Fin 3 → Nat} (a : x 0 = y 0) (b : x 1 = y 1)
    (c : x 2 = y 2) : x = y := funext (Fin.cases a (Fin.cases b (Fin.cases c (fun i => i.elim0))))

theorem addition_valid (a b : Nat) :
    Valid Peano.model (addition a b).2 (triple a b (addition a b).1) := by
  induction b with
  | zero => exact ⟨⟨rfl, rfl⟩, fun j => j.elim0, triple_ext rfl rfl rfl⟩
  | succ b ih =>
    refine ⟨⟨rfl, Set.mem_univ _⟩, Fin.cases ?_ (fun j => j.elim0), triple_ext rfl rfl rfl⟩
    apply Eq.mp _ ih
    congr 1
    exact triple_ext rfl rfl rfl

theorem multiplication_valid (a b : Nat) :
    Valid runtime (multiplication a b).2 (triple a b (multiplication a b).1) := by
  induction b with
  | zero => exact ⟨⟨rfl, rfl⟩, fun j => j.elim0, triple_ext rfl rfl rfl⟩
  | succ b ih =>
    refine ⟨⟨rfl, Set.mem_univ _, ?_⟩, Fin.cases ?_ (fun j => j.elim0), triple_ext rfl rfl rfl⟩
    · let p := (multiplication a b).1
      let ρ : Fin 4 → Nat := Fin.cases a (triple b p (addition p a).1)
      change (Compile.invoke addPremise).eval runtime Fin.elim0 ρ = true
      rw [runtime_eq]
      apply (Compile.eval_invoke Peano.model Fin.elim0 add addPremise ρ).mpr
      change (addPremise.fact Peano.model Fin.elim0 ρ).2 ∈ add.denotes Peano.model Fin.elim0 0
      have e : (addPremise.fact Peano.model Fin.elim0 ρ).2 = triple p a (addition p a).1 :=
        triple_ext rfl rfl rfl
      rw [e]
      exact (add_iff _ _ _).mpr (addition_eq p a).symm
    · apply Eq.mp _ ih
      congr 1
      exact triple_ext rfl rfl rfl

end Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Proofs
