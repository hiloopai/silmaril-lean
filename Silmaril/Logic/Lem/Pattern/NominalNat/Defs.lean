module

public import Silmaril.Logic.Lem.Pattern.NominalNat.Terms
import Silmaril.Proofs.Logic.Lem.Pattern.NominalNat

/-! # Certified literal and shift views for Num.natural -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.NominalNat
open Core Library
open Scalar (natural)

variable {base : TypeModel} {F : Fragment} {M : @Model (Scalar.types base) F}
  {O : @Observations (Scalar.types base)} {n : Nat}
  (S : @Includes (Scalar.types base) _ _ M (Scalar.model base))
  (D : @Includes (Scalar.types base) _ _ M (@Data.model (Scalar.types base)))

theorem numeral_eval {d} {Γ : Ctx n d} (k : Nat) (δ : TyEnv n) (ρ : @Env _ _ (Scalar.types base) δ Γ) :
    letI := Scalar.types base
    (numeral S k).eval M δ ρ = k := Proofs.numeral_eval S k δ ρ

theorem add_eval (k : Nat) (δ : TyEnv n) (y : Nat) :
    letI := Scalar.types base
    (add S k).value M δ y = y + k := Proofs.add_eval S k δ y

section
variable {d : Nat} {Γ : Ctx n d} (k : Nat) (δ : TyEnv n) (ρ : @Env n d (Scalar.types base) δ Γ)

theorem equal_law (u : Term F Γ natural) :
    letI := Scalar.types base
    (equal S D k u).eval M δ ρ = true ↔ u.eval M δ ρ = (numeral S k).value M δ :=
  Proofs.equal_law S D k δ ρ u

theorem offset_law (u : Term F Γ natural) (y : Nat) :
    letI := Scalar.types base
    u.eval M δ ρ = (add S k).value M δ y ↔
      (le S (numeral S k) u).eval M δ ρ = true ∧ (subtract S k u).eval M δ ρ = y :=
  Proofs.offset_law S k δ ρ u y

theorem offset_route (h : Observed base O) (x : Nat) :
    letI := Scalar.types base
    letI := O
    (Cube.successors k).accepts (observe δ natural x) →
    ∃ y : Nat, x = (add S k).value M δ y ∧
      ∀ p, observe δ natural y p = observe δ natural x (List.replicate k false ++ p) :=
  Proofs.offset_route S k δ h x

end

def constant (h : Observed base O) (k : Nat) : @Constant (Scalar.types base) O _ n M natural :=
  letI := Scalar.types base
  letI := O
  { value := numeral S k
    test u := equal S D k u
    law δ ρ u := equal_law S D k δ ρ u
    route? := if k > unaryLimit then none else some ⟨Cube.numeral k, [], fun δ x hit => by
      have e := Cube.numeral_sound k x ((h δ x) ▸ hit)
      exact ⟨x, ⟨e.trans (numeral_eval S k δ _).symm, rfl⟩, fun _ => rfl⟩⟩ }

/-- The shift uses the ordinary constructor relation, with addition as its
introduction form. Its inverse is truncated subtraction on inputs at least k. -/
def offset (h : Observed base O) (k : Nat) :
    letI := Scalar.types base
    letI := O
    View M (.ctor (add (n := n) S k)) :=
  letI := Scalar.types base
  letI := O
  { test u := le S (numeral S k) u
    select u := subtract S k u
    law δ ρ u y := offset_law S k δ ρ u y
    route? := if k > unaryLimit then none else
      some ⟨Cube.successors k, List.replicate k false, fun δ x hit => offset_route S k δ h x hit⟩ }

end Silmaril.Logic.Lem.Pattern.NominalNat
