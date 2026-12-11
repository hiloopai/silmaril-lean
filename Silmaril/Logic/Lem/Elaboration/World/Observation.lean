module

public import Silmaril.Logic.Lem.Core.Defs

/-! # Positive observations about actual interpretations of primitive symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

inductive IntOp where
  | gt | add | sub
  deriving DecidableEq

def IntOp.type (op : IntOp) (a : Ty 0) := Ty.arr a (.arr a (if op = .gt then .bool else a))

def IntOp.result : IntOp → Type
  | .gt => Bool
  | .add | .sub => Int

def IntOp.run : (op : IntOp) → Int → Int → op.result
  | .gt => fun x y => decide (y < x)
  | .add => Int.add
  | .sub => Int.sub

/-- An observation cannot authorize a source spelling. A definition key
is only a hint for lookup. The quotient case certifies the scheme,
carrier and actual value on every parameter assignment. -/
inductive Observation {D : TypeModel} (s : Scheme) (v : (δ : TyEnv s.arity) → @Val _ D δ s.body) where
  | opaque
  | definition (key : List String)
  | quotient (a : Ty 0) (scheme : s = ⟨0, .arr a (.arr a a)⟩)
      (carrier : @Val _ D Fin.elim0 a = Nat) (law : ∀ δ, HEq (v δ) Nat.div)

  | integer (a : Ty 0) (op : IntOp) (scheme : s = ⟨0, op.type a⟩)
      (carrier : @Val _ D Fin.elim0 a = Int) (law : ∀ δ, HEq (v δ) op.run)
  | universal (law : HEq v (fun (δ : TyEnv 1) (p : (δ 0).carrier → Bool) =>
      @decide _ (Classical.propDecidable (∀ x, p x = true))))

/-- Transport proofs only, so consumers can inspect the tag even
when the carrier tables are only propositionally equal. -/
def Observation.transport {D E : TypeModel} {s : Scheme} {v u}
    (h : D = E) (eq : HEq v u) : @Observation D s v → @Observation E s u
  | .opaque => .opaque
  | .definition k => .definition k
  | .quotient a sig c law => .quotient a sig (by cases h; exact c) (by cases h; cases eq; exact law)
  | .integer a op sig c law => .integer a op sig (by cases h; exact c) (by cases h; cases eq; exact law)
  | .universal law => .universal (by cases h; cases eq; exact law)

variable {D : TypeModel} {F G : Fragment} {M : @Model D F} {N : @Model D G}

abbrev Observe (M : @Model D F) := (s : Scheme) → (c : F.Const s) → Observation s (M s c)

def Observe.unknown : Observe M := fun _ _ => .opaque

def Observe.sum (x : Observe M) (y : Observe N) : Observe (@Model.sum D _ _ M N)
  | s, .inl c => x s c
  | s, .inr c => y s c

end Silmaril.Logic.Lem.Elaboration
