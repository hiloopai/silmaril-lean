module

public import Silmaril.Logic.Lem.Library.Strings.Pattern.Terms

/-! # Inversion and coverage on the byte sequence carrier -/

namespace Silmaril.Logic.Lem.Library.Strings.Patterns.Proofs
open Core Pattern Datatype.Adapter
open Scalar (string char)
variable {base : TypeModel} {F : Fragment} {M : @Model (Scalar.types base) F}
  {n d : Nat} {Γ : Ctx n d} (T : Coverage.Table (Scalar.types base)) (k : Kit base M)
  (δ : TyEnv n) (ρ : @Env n d (Scalar.types base) δ Γ) (s : Term F Γ string)

private theorem stringBits (xs : List UInt8) :
    @observe (Scalar.types base) (Coverage.observations (table T rfl)) _ δ string xs = byteBits xs := by
  change (Coverage.observations (table T rfl)).named (Scalar.head [] "string") _ _ _ xs = _
  rw [Coverage.unfolding]
  rfl

private theorem charBits (x : UInt8) :
    @observe (Scalar.types base) (Coverage.observations (table T rfl)) _ δ char x = .zero := by
  change (Coverage.observations (table T rfl)).named (Scalar.head [] "char") _ _ _ x = _
  rw [Coverage.unfolding]
  rfl

public theorem empty_eval :
    letI := Scalar.types base
    k.empty.value M δ = ([] : List UInt8) := by
  let _ := Scalar.types base
  simp only [Kit.empty, Term.value, Includes.eval]; rfl

private theorem explode_eval :
    letI := Scalar.types base
    (k.explode s).eval M δ ρ = s.eval M δ ρ :=
  letI := Scalar.types base
  congrFun (k.scalar.eval δ Scalar.External.toCharList.term ρ) (s.eval M δ ρ)

private theorem implode_eval (cs : Term F Γ (.list char)) :
    letI := Scalar.types base
    (k.implode cs).eval M δ ρ = cs.eval M δ ρ :=
  letI := Scalar.types base
  congrFun (k.scalar.eval δ Scalar.External.toString.term ρ) (cs.eval M δ ρ)

public theorem make_eval (p : UInt8 × List UInt8) :
    letI := Scalar.types base
    k.make.value M δ p = p.1 :: p.2 := by
  let _ := Scalar.types base
  simp only [Kit.make, explode_eval, implode_eval, Term.value, Term.eval, Includes.eval]; rfl

public theorem empty_test :
    letI := Scalar.types base
    (k.isEmpty s).eval M δ ρ = true ↔ s.eval M δ ρ = k.empty.value M δ := by
  let _ := Scalar.types base
  rw [empty_eval]
  simp only [Kit.isEmpty, explode_eval, Term.eval, Includes.eval]
  exact List.isEmpty_iff

public theorem cons_test (y : UInt8 × List UInt8) :
    letI := Scalar.types base
    s.eval M δ ρ = k.make.value M δ y ↔
      (k.nonempty s).eval M δ ρ = true ∧ (k.split s).eval M δ ρ = y := by
  let _ := Scalar.types base
  rw [make_eval]
  simp only [Kit.nonempty, Kit.split, explode_eval, implode_eval, Term.eval, Includes.eval]
  exact Primitives.cons_iff (0 : UInt8) (s.eval M δ ρ) y

public theorem empty_route (x : List UInt8) :
    letI := Scalar.types base
    letI := Coverage.observations (table T rfl)
    Cube.accepts [([], false)] (observe δ string x) → x = k.empty.value M δ := by
  intro hit
  have bit := hit _ (.head _)
  rw [stringBits] at bit
  cases x
  · exact (empty_eval k δ).symm
  · contradiction

public theorem cons_route (x : List UInt8) :
    letI := Scalar.types base
    letI := Coverage.observations (table T rfl)
    Cube.accepts [([], true)] (observe δ string x) →
    ∃ y : UInt8 × List UInt8, x = k.make.value M δ y ∧
      ∀ p, observe δ (.prod char string) y p = observe δ string x (false :: p) := by
  intro hit
  have bit := hit _ (.head _)
  rw [stringBits] at bit
  cases x with
  | nil => contradiction
  | cons c cs =>
    refine ⟨(c, cs), (make_eval k δ (c, cs)).symm, fun p => ?_⟩
    let _ := Scalar.types base
    let _ := Coverage.observations (table T rfl)
    change (Bits.prod (observe δ char c) (observe δ string cs)) p = _
    rw [charBits, stringBits, stringBits]; rfl

end Silmaril.Logic.Lem.Library.Strings.Patterns.Proofs
