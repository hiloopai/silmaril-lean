module

public import Silmaril.Logic.Lem.Reconstruction.Language.Extras
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Thms
public import Silmaril.Logic.Lem.Sugar.Thms

/-! # Local realization conditions for source expression forms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Extras
open Core Expression Library

variable {T D : TypeModel} {F : Fragment} {g : Store} {ns : Elaboration.Namespace}
  {ps : List String} {sizes : List (String × Nat)} {foreign : Bool} {δ : TyEnv ps.length}

def Atoms.code (data : Hom Data.fragment F) (scalar : Hom Scalar.fragment F)
    (backend : Hom (tokens g) F) : Handler (Atoms g ns ps sizes foreign) (Site.Code F)
  | _, _, _, .unit, _ => Scalar.litUnit.map scalar
  | _, _, _, .char (k := k) _, _ => (Scalar.litChar k.toUInt8).map scalar
  | _, _, _, .string (s := s), _ => (Scalar.litString (Surface.Literal.stringBytes s)).map scalar
  | _, _, _, .number (k := k) _ _, cs => .app (cs 0) ((Scalar.payload k).map scalar)
  | _, _, _, .size (v := k) _, _ => (Data.numeral k).map data
  | _, _, _, .typed _, cs => cs 0
  | _, _, _, .backend r _, _ => .global (r.map backend)

structure ScalarValues (v : @Patterns.Ops (Scalar.types T) _ δ) : Prop where
  unit : v.unit = ()
  char : ∀ c, v.char c = c
  string : ∀ bytes, v.string bytes = bytes
  numeral : ∀ k, v.numeral k = k

structure Positional (v : @Patterns.Ops (Numeric.Vector.types T) _ δ) : Prop where
  bit : ∀ b, v.bit b = b
  vector : ∀ a w xs, v.vector a w xs = xs
  get : ∀ a w xs i, v.get a w xs i = xs i

/-- Compare only the field observations of a proposed target value.
Unmentioned fields must agree with the preceding record. -/
def Supplied.Observed {a : Ty ps.length} {r : RecordLayout ns a} {fs}
    (x : Supplied r fs) (xs : x.Values (D := D) δ) (get : Selectors (D := D) δ)
    (v : Val δ a) (base : Option (Val δ a)) : Prop :=
  (∀ i, r.read get v (x.slot i) = xs i) ∧
  (∀ old, base = some old → ∀ j, (¬ ∃ i, x.slot i = j) → r.read get v j = r.read get old j)

/-- The recursive hypothesis for a bound continuation. The empty option
is a pattern miss. The child can expose a set by its membership function. -/
def Branches [O : @Pattern.Observations D] {M : @Model D F} {l : Pattern.Locals ps.length}
    {a b : Ty ps.length} (p : Pattern.Pat M a) (ρ : Env δ l.ctx)
    (rest : Sugar.Expr M (p.scope l) b) (k : Val δ a → Option (Val δ b)) : Prop :=
  ∀ x y, k x = some y ↔ ∃ σ, p.Matches δ x l ρ σ ∧ rest.Denotes δ σ y

end Silmaril.Logic.Lem.Reconstruction.Language.Extras
