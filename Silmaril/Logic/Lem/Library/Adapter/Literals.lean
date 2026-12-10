module

public import Silmaril.Logic.Lem.Library.Scalar.Thms
public import Silmaril.Logic.Lem.Library.Boolean.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Values of scalar literals in any world containing the library -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Adapter
open Core Elaboration

abbrev fragment := Scalar.fragment.sum Boolean.fragment

def model (base : TypeModel) : @Model (Scalar.types base) fragment :=
  letI := Scalar.types base
  (Scalar.model base).sum Boolean.model

abbrev Imports (base : TypeModel) (w : World) (hd : w.types = Scalar.types base) :=
  @Pattern.Includes (Scalar.types base) _ _ (w.runtimeAt hd) (model base)

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {base : TypeModel}

section
variable {w : World} {hd : w.types = Scalar.types base}

def Imports.scalar (i : Imports base w hd) :
    @Pattern.Includes (Scalar.types base) _ _ (w.runtimeAt hd) (Scalar.model base) :=
  letI := Scalar.types base
  includeThrough i ⟨Hom.left, rfl⟩

/-- The class handler must resolve and justify the method at the required
type. Constructing a payload here never selects an instance. -/
def applyNumeral {a : Ty n} (i : Imports base w hd) (method : Term w.frag Γ (.arr Scalar.numeral a))
    (k : Nat) : Term w.frag Γ a :=
  letI := Scalar.types base
  .app method ((Scalar.payload k).map i.scalar.hom)

theorem eval_applyNumeral {a : Ty n} (i : Imports base w hd) (method : Term w.frag Γ (.arr Scalar.numeral a))
    (k : Nat) (δ : TyEnv n) (ρ : @Env _ _ (Scalar.types base) δ Γ) :
    letI := Scalar.types base
    (applyNumeral i method k).eval (w.runtimeAt hd) δ ρ = method.eval (w.runtimeAt hd) δ ρ k := by
  let _ := Scalar.types base
  simp only [applyNumeral, Term.eval, i.scalar.eval]; rfl

end

/-- Independent equations on every open environment. The character rule
requires exact recovery of the original code, even at the byte boundary. -/
inductive Literal (M : @Model (Scalar.types base) F) (Γ : Ctx n d) :
    Surface.ExprNode → (a : Ty n) → Term F Γ a → Prop where
  | unit {u : Term F Γ Scalar.unit} :
      (∀ δ ρ, @Term.eval _ (Scalar.types base) _ M δ _ _ _ u ρ = ()) →
      Literal M Γ (.lit .unit) Scalar.unit u
  | bit {b u} :
      (∀ δ ρ, @Term.eval _ (Scalar.types base) _ M δ _ _ Scalar.bit u ρ = b) →
      Literal M Γ (.lit (.bit b)) Scalar.bit u
  | char {s c u} :
      (∀ δ ρ, UInt8.toNat (@Term.eval _ (Scalar.types base) _ M δ _ _ Scalar.char u ρ) = c) →
      Literal M Γ (.lit (.char s c)) Scalar.char u
  | string {s decoded u} :
      (∀ δ ρ, @Term.eval _ (Scalar.types base) _ M δ _ _ Scalar.string u ρ =
        decoded.toUTF8.data.toList) →
      Literal M Γ (.lit (.str s decoded)) Scalar.string u

def reserved : Surface.ExprNode → Bool
  | .lit .unit | .lit (.bit ..) | .lit (.char ..) | .lit (.str ..) => true
  | _ => false

def lowerLiteral (w : World) {hd} (i : Imports base w hd) (Γ : Ctx n d)
    (e : Surface.Expr) :
    Check {u : Inferred w.frag Γ // Literal (w.runtimeAt hd) Γ e.val u.1 u.2} :=
  letI := Scalar.types base
  let embed {a : Ty n} (u : Term Scalar.fragment Γ a) := u.map i.scalar.hom
  match e with
  | ⟨_, .lit .unit⟩ =>
    .ok ⟨⟨_, embed Scalar.litUnit⟩, .unit (by intro δ ρ; simp only [embed, i.scalar.eval]; rfl)⟩
  | ⟨_, .lit (.bit b)⟩ =>
    .ok ⟨⟨_, embed (Scalar.litBit b)⟩, .bit (by intro δ ρ; simp only [embed, i.scalar.eval]; rfl)⟩
  | ⟨span, .lit (.char raw c)⟩ =>
    if fits : c < 256 then
      .ok ⟨⟨_, embed (Scalar.litChar c.toUInt8)⟩, .char (by
        intro δ ρ; simp only [embed, i.scalar.eval]; exact (Scalar.char_exact (Γ := Γ) raw c fits).2)⟩
    else reject span "character outside byte range"
  | ⟨_, .lit (.str _ decoded)⟩ =>
    .ok ⟨⟨_, embed (Scalar.litString decoded.toUTF8.data.toList)⟩,
      .string (by intro δ ρ; simp only [embed, i.scalar.eval]; rfl)⟩
  | _ => reject e.span "expected a scalar literal"

end Silmaril.Logic.Lem.Library.Adapter
