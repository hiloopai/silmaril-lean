module

public import Silmaril.Logic.Lem.Inference.Defs
public import Silmaril.Logic.Lem.Elaboration.Shape.Defs

/-! # Specializing a grouped rank-one function at the entire operand spine -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core Inference
variable {n m : Nat}

/-- The declarative constraint on a call, in the language of keys.
The residual type can itself be an arrow. -/
def Fits (f : Ty m) (ds : List (Ty n)) (expected : Option (Ty n))
    (τ : Fin m → Ty n) (b : Ty n) : Prop :=
  f.subst τ = ds.foldr Ty.arr b ∧ ∀ t ∈ expected, b = t

instance {f : Ty m} {ds : List (Ty n)} {h τ b} : Decidable (Fits f ds h τ b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The result metavariable follows the block of scheme parameters. -/
def target (m : Nat) (ds : List (Ty n)) (expected : Option (Ty n)) : Pattern n :=
  ds.foldr (fun a t => Pattern.arrow (Pattern.encode Pattern.rigid a) t)
    ((expected.map (Pattern.encode Pattern.rigid)).getD (.var m))

def equation (f : Ty m) (ds : List (Ty n)) (expected : Option (Ty n)) : Equations (@Head.arity n) :=
  [(instantiate ⟨m, f⟩ 0, target m ds expected)]

/-- A solution must agree with the given Core instance at each index
and determine the source arguments uniquely, before carrier erasure. -/
structure Specialization {s : Core.Scheme} (f : Scheme s) (σ : Fin s.arity → Ty n)
    (ds : List (Ty n)) (b : Ty n) (expected : Option (TupleShape.Key b)) where
  args : ∀ i, TupleShape.Key (σ i)
  result : TupleShape.Key b
  fits : Fits f.val ds (expected.map Subtype.val) (fun i => (args i).val) result.val
  determined : ∀ τ t, Fits f.val ds (expected.map Subtype.val) τ t → τ = fun i => (args i).val

end Silmaril.Logic.Lem.Elaboration.Shape
