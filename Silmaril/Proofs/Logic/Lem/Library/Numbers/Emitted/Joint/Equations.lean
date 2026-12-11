module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Equations
import all Init.Data.Repr
import Silmaril.Logic.Lem.Shallow.Notation

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Proofs
open Core
open scoped Shallow
set_option maxRecDepth 8192

private noncomputable def expected (isa : Bool) : (o : Operation) → V (o.ref isa).type
  | .rationalPower => if isa then Powers.rational .isabelle () else Powers.rational Standard.holNumbers (0 : Rat)
  | .realPower => fun (b : ℝ) (n : Int) => b ^ n
  | .rationalFraction => if isa then Rat.divInt else Rational.holCons 0
  | .realFraction => fun (n b : Int) => (n : ℝ) / (b : ℝ)
  | .integerRoot => fun (i : Int) => ⌊Reals.root isa (i : ℝ)⌋
  | .decimal => if isa then Decimal.isabelle 0 else Decimal.hol

private theorem named (isa : Bool) (o : Operation) : run isa (o.ref isa) = expected isa o := by
  cases isa <;> cases o <;> lem_rfl

private theorem fraction (isa : Bool) (n b : Int) :
    divide isa (Rat.ofInt n) (Rat.ofInt b) = expected isa .rationalFraction n b := by
  cases isa
  · exact (Rational.hol_fraction_iff _ _ 0 n b).mpr (.inr (.inl rfl))
  · exact Rational.isabelle_fraction n b

public theorem law_iff (isa : Bool) (o : Operation) (f : V (o.ref isa).type) :
    o.Law isa f ↔ f = run isa (o.ref isa) := by
  rw [named]
  cases o with
  | rationalPower =>
    cases isa
    · exact Powers.rational_iff Standard.holNumbers (0 : Rat) f
    · exact Powers.rational_iff .isabelle () f
  | realPower => exact Powers.real_iff f
  | rationalFraction =>
    refine ⟨fun h => funext fun n => funext fun b => (h n b).trans (fraction isa n b),?_⟩
    rintro rfl n b; exact (fraction isa n b).symm
  | realFraction =>
    exact ⟨fun h => funext fun n => funext (h n),fun e n b => congrFun (congrFun e n) b⟩
  | integerRoot =>
    refine ⟨fun h => funext fun i => (h i).trans (Reals.integerRoot_eq isa i).symm,?_⟩
    rintro rfl n; exact Reals.integerRoot_eq isa n
  | decimal => cases isa <;> exact ⟨fun h => funext h,fun e s => congrFun e s⟩

public theorem equations_iff (isa : Bool) (r : Ref F 0) (v : V r.type) :
    Equations isa r v ↔ v = run isa r := by
  constructor
  · intro h
    by_cases e : ∃ o, r = Operation.ref isa o
    · obtain ⟨o,rfl⟩ := e
      exact (law_iff isa o v).mp (h.1 o rfl)
    · exact h.2 (fun o eq => e ⟨o,eq⟩)
  · rintro rfl; refine ⟨?_,fun _ => rfl⟩
    rintro o rfl
    exact (law_iff isa o _).mpr rfl

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Proofs
