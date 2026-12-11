module

public import Silmaril.Logic.Lem.Library.Scalar.Defs
public import Silmaril.Logic.Lem.Core.ToHOL.Thms

/-! # Equations in the scalar model and its induced HOL interpretation -/

public section
namespace Silmaril.Logic.Lem.Library.Scalar
open Core

theorem types_other (base : TypeModel) (c : TypeCtor) (h : c ∉ heads) :
    (types base).interpret c = base.interpret c := by
  cases c with | mk p n a b =>
    unfold types; dsimp
    split <;> first | rfl | exact (h (by decide)).elim

theorem types_heads (base other : TypeModel) (c : TypeCtor) (h : c ∈ heads) :
    (types base).interpret c = (types other).interpret c := by
  simp [heads, Elaboration.scalarTypes] at h
  rcases h with h|h|h|h|h|h|h|h <;> subst c <;> rfl

theorem Realizes.eq_types {D : TypeModel} (h : Realizes D) : types D = D := by
  refine congrArg TypeModel.mk (funext fun c => ?_)
  exact if which : c ∈ heads then (types_heads D .unit c which).trans (h c which).symm
    else types_other D c which

theorem realizes_types (base : TypeModel) : Realizes (types base) := types_heads base .unit

theorem Realizes.congr {D T : TypeModel} (h : Realizes D)
    (same : ∀ c ∈ heads, T.interpret c = D.interpret c) : Realizes T :=
  fun c hc => (same c hc).trans (h c hc)

variable {n d : Nat} {Γ : Ctx n d} (base : TypeModel) (δ : TyEnv n)
  (ρ : @Env n d (types base) δ Γ)

theorem External.eval (e : External) :
    letI := types base
    e.term.eval (model base) δ ρ = e.meaning base δ := by
  cases e <;> first | rfl | (cases ‹Number› <;> rfl)

theorem External.hol_iff (e : External) :
    letI := types base
    letI := ToHOL.families fragment δ
    letI := ToHOL.primitives (model base) δ
    ∀ free z, HOL.Eval (ToHOL.ctx fragment Γ) free (ToHOL.env fragment δ ρ)
      (ToHOL.term (e.term (Γ := Γ)).erase) (ToHOL.ty fragment e.ty) z ↔
      z = ToHOL.encode fragment δ e.ty (e.meaning base δ) := by
  letI := types base
  intro free z
  rw [ToHOL.eval_iff, e.eval base δ ρ]

theorem eval_unit :
    letI := types base
    litUnit.eval (model base) δ ρ = () := rfl

theorem eval_bit (b : Bool) :
    letI := types base
    (litBit b).eval (model base) δ ρ = b := rfl

theorem eval_char (c : UInt8) :
    letI := types base
    (litChar c).eval (model base) δ ρ = c := rfl

theorem char_exact (spelling : String) (code : Nat) (h : code < 256) :
    literal? Γ (.char spelling code) = some ⟨char, litChar code.toUInt8⟩ ∧
      code.toUInt8.toNat = code := by
  simp [literal?, h, Nat.mod_eq_of_lt h]

theorem eval_string (bytes : List UInt8) :
    letI := types base
    (litString bytes).eval (model base) δ ρ = bytes := rfl

theorem eval_payload (k : Nat) :
    letI := types base
    (payload k).eval (model base) δ ρ = k := rfl

/-- Compose actual typed calls. String length counts bytes. -/
theorem roundtrip (t : Term fragment Γ string) :
    letI := types base
    (Term.app External.toString.term (.app External.toCharList.term t)).eval (model base) δ ρ =
      t.eval (model base) δ ρ := rfl

theorem length_literal (bytes : List UInt8) :
    letI := types base
    (Term.app External.stringLength.term (litString bytes)).eval (model base) δ ρ = bytes.length :=
  rfl

theorem subtract_integer (x y : Nat) :
    letI := types base
    let castNum := (External.fromNumeral .integer).term (Γ := Γ)
    let sub := (External.arithmetic .integer .minus).term (Γ := Γ)
    (Term.app (.app sub (.app castNum (payload x))) (.app castNum (payload y))).eval
      (model base) δ ρ = (Int.ofNat x - Int.ofNat y) := rfl

end Silmaril.Logic.Lem.Library.Scalar
