module

public import Silmaril.Logic.Lem.Pattern.NominalNat.Terms

namespace Silmaril.Logic.Lem.Pattern.NominalNat.Proofs
open Core Library
open Scalar (natural)

variable {base : TypeModel} {F : Fragment} {M : @Model (Scalar.types base) F}
  (S : @Includes (Scalar.types base) _ _ M (Scalar.model base))
  (D : @Includes (Scalar.types base) _ _ M (@Data.model (Scalar.types base)))
  {n d : Nat} {Γ : Ctx n d} (k : Nat) (δ : TyEnv n) (ρ : @Env n d (Scalar.types base) δ Γ)

public theorem numeral_eval :
    letI := Scalar.types base
    (numeral S k).eval M δ ρ = k := by
  let _ := Scalar.types base
  simp only [numeral, Includes.eval]
  rfl

public theorem add_eval (y : Nat) :
    letI := Scalar.types base
    (add S k).value M δ y = y + k := by
  let _ := Scalar.types base
  simp only [add, Term.value, Includes.eval]
  rfl

public theorem equal_law (u : Term F Γ natural) :
    letI := Scalar.types base
    (equal S D k u).eval M δ ρ = true ↔ u.eval M δ ρ = (numeral S k).value M δ := by
  let _ := Scalar.types base
  simp only [equal, le, branch, Term.value, Term.eval, Includes.eval, numeral_eval]
  let x : Nat := u.eval M δ ρ
  change (if decide (k ≤ x) then decide (x ≤ k) else false) = true ↔ x = k
  simp
  omega

public theorem offset_law (u : Term F Γ natural) (y : Nat) :
    letI := Scalar.types base
    u.eval M δ ρ = (add S k).value M δ y ↔
      (le S (numeral S k) u).eval M δ ρ = true ∧ (subtract S k u).eval M δ ρ = y := by
  let _ := Scalar.types base
  simp only [add_eval, le, subtract, Term.eval, Includes.eval, numeral_eval]
  exact Primitives.offset_iff k (u.eval M δ ρ) y

variable {O : @Observations (Scalar.types base)} (h : Observed base O)

include h in
public theorem offset_route (x : Nat) :
    letI := Scalar.types base
    letI := O
    (Cube.successors k).accepts (observe δ natural x) →
    ∃ y : Nat, x = (add S k).value M δ y ∧
      ∀ p, observe δ natural y p = observe δ natural x (List.replicate k false ++ p) := by
  intro e
  rw [h δ x] at e
  obtain ⟨y, eq, bits⟩ := Cube.successors_sound k x e
  exact ⟨y, eq.trans (add_eval S k δ y).symm, by rw [h δ y, h δ x]; exact bits⟩

end Silmaril.Logic.Lem.Pattern.NominalNat.Proofs
