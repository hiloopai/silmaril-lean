module

public import Silmaril.Logic.Lem.Library.Strings.DecimalDisplay.Defs
import all Silmaril.Logic.Lem.Library.Strings.DecimalDisplay.Defs
import Silmaril.Proofs.Logic.Lem.Library.Strings.Occurrence

/-! # Read the live wrappers including the closed helper substitution -/

namespace Silmaril.Logic.Lem.Library.Strings.DecimalDisplay.Proofs
open Core Shallow Recursion.Ranked.Digits Strings.Proofs.Occurrence

set_option maxRecDepth 40000

noncomputable section
variable (isa b : Bool)
attribute [local irreducible] linked signed unsigned

private def scheme : Scheme := ⟨0, .arr (if b then Scalar.natural else .nat) (.arr chars chars)⟩
private def name := if b then "stringFromNaturalHelper" else "stringFromNatHelper"
private def helper := (value? (linked true b).val ["String_extra", name b] (scheme b)).get
  (by cases b <;> lem_rfl)

-- The helper occurrence carries the substitution read from the original
-- checked wrapper. Its (empty) assignment may differ by conversion.
private def args : Option Args := do
  let rs ← refs? (linked true b).val.world (unsignedSpec b).key
  rs.findSome? fun r =>
    if h : r.scheme = scheme b then
      some (cast (congrArg (fun s => Fin s.arity → Ty 0) h) r.args)
    else none

private def assignment : TyEnv 0 :=
  fun i => @Ty.denote _ D Fin.elim0 ((args b).get (by cases b <;> lem_rfl) i)

private def invoke (δ : TyEnv 0) : Bool → Nat → List UInt8 → List UInt8
  | false => (helper false).apply δ
  | true => (helper true).apply δ

open Classical in
private def test (n : Nat) : Bool :=
  decide (∀ p : Nat → Bool, (if p n then p 0 else true) = true)

private theorem test_eq (n : Nat) : test n = true ↔ n = 0 := by
  classical
  unfold test
  rw [decide_eq_true_eq]
  constructor
  · intro h
    have := h (fun m => m == n)
    exact (show 0 = n by simpa using this).symm
  · rintro rfl p
    cases p 0 <;> rfl

private theorem read (n : Nat) :
    magnitude true Fin.elim0 b n = if test n then [48] else invoke (assignment b) b n [] := by
  cases b <;> lem_rfl

private theorem invoke_nat : invoke Fin.elim0 false = digits := by lem_rfl
private theorem invoke_natural : invoke Fin.elim0 true = digits := by lem_rfl

private theorem invoke_eq : invoke (assignment b) b = digits := by
  rw [show assignment b = Fin.elim0 from funext fun i => i.elim0]
  cases b
  · exact invoke_nat
  · exact invoke_natural

private theorem unsigned_isa (n : Nat) : magnitude true Fin.elim0 b n = decimal n := by
  rw [read, invoke_eq]; simp only [test_eq, decimal]

private theorem unsigned_hol : magnitude false Fin.elim0 b = decimal := by
  cases b <;> lem_rfl

public theorem unsigned_eq (δ : TyEnv 0) : magnitude isa δ b = decimal := by
  rw [show δ = Fin.elim0 from funext fun i => i.elim0]
  cases isa
  · exact unsigned_hol b
  · exact funext (unsigned_isa b)

private def uses : Option (Args × Args) := do
  let rs ← refs? (linked isa b).val.world (signedSpec b).key
  let slots := rs.filterMap fun r =>
    if h : r.scheme = (unsignedSpec b).scheme then
      some (cast (congrArg (fun s => Fin s.arity → Ty 0) h) r.args)
    else none
  let [neg, pos] := slots | none
  return (neg, pos)

-- The signed definition calls the unsigned one once in each arm.
private def branch (negative : Bool) : TyEnv 0 :=
  let pair := (uses isa b).get (by cases isa <;> cases b <;> lem_rfl)
  fun i => @Ty.denote _ D Fin.elim0 ((if negative then pair.1 else pair.2) i)

private theorem read_signed (n : Int) :
    signedValue isa b n = if decide (n < 0)
      then 45 :: magnitude isa (branch isa b true) b n.natAbs
      else magnitude isa (branch isa b false) b n.natAbs := by
  cases isa <;> cases b <;> lem_rfl

public theorem signed_eq (n : Int) : signedValue isa b n = signedDecimal n := by
  simp only [read_signed, unsigned_eq, decide_eq_true_eq, signedDecimal]

public theorem unsigned_realized : (unsignedSpec b).Realized (linked isa b).val.world.frame := by
  have k : (unsigned isa b).key = (unsignedSpec b).key := by cases isa <;> cases b <;> lem_rfl
  apply (Numbers.Op.realized_iff (unsigned isa b) k).mpr
  cases b
  · exact unsigned_eq isa false Fin.elim0
  · exact unsigned_eq isa true Fin.elim0

public theorem signed_realized : (signedSpec b).Realized (linked isa b).val.world.frame := by
  have k : (signed isa b).key = (signedSpec b).key := by cases isa <;> cases b <;> lem_rfl
  apply (Numbers.Op.realized_iff (signed isa b) k).mpr
  cases b
  · exact funext (signed_eq isa false)
  · exact funext (signed_eq isa true)

end
end Silmaril.Logic.Lem.Library.Strings.DecimalDisplay.Proofs
