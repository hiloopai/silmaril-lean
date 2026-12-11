module

public import Silmaril.Logic.Lem.Library.Adapter.Thms
public import Silmaril.Logic.Lem.Library.Basic.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Source
public import Silmaril.Logic.Lem.ToIsabelle.Thms

/-! # Primitive equations as assertions in the two induced target models -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library
open Core HOL4.FromLem

namespace Adapter

variable {w : Elaboration.World} (q : Elaboration.Claim w)

/-- Adapted files run in the designated runtime, including the basis symbols. -/
theorem run_iff : q.term.close.holds ⟨w.types, w.runtime⟩ ↔ q.run = true := by
  refine ⟨fun h => h _ _, fun h δ ρ => ?_⟩
  cases (show δ = Fin.elim0 from funext fun i => i.elim0)
  cases (show ρ = (fun i => i.elim0) from funext fun i => i.elim0); exact h

theorem hol4_run_iff (V : Family.Supply) :
    Family.family.holds ⟨w.types, w.runtime⟩ (Family.claim V q) ↔ q.run = true :=
  (Family.sat_iff V _ _).trans (run_iff q)

theorem isabelle_run_iff :
    (ToIsabelle.translate q.term.close).holds (ToIsabelle.expand ⟨w.types, w.runtime⟩) ↔
      q.run = true := by
  rw [ToIsabelle.satisfaction, ToIsabelle.restrict_expand, run_iff]

end Adapter

namespace Boolean

def interpretation (base : TypeModel) : Interpretation world.frag := ⟨base, @world.model base⟩

theorem Op.holds_iff (o : Op) (x y : Bool) (base : TypeModel) :
    (o.applied x y).close.holds (interpretation base) ↔ o.result x y = true := by
  cases o <;> exact ⟨fun h => h Fin.elim0 (fun i => i.elim0), fun h _ _ => h⟩

theorem Op.hol4_iff (V : Family.Supply) (o : Op) (x y : Bool) (base : TypeModel) :
    Family.family.holds (interpretation base) (Family.sentence V (o.applied x y).close) ↔
      o.result x y = true :=
  (Family.sat_iff ..).trans (o.holds_iff x y base)

theorem Op.isabelle_iff (o : Op) (x y : Bool) (base : TypeModel) :
    (ToIsabelle.translate (o.applied x y).close).holds (ToIsabelle.expand (interpretation base)) ↔
      o.result x y = true := by
  rw [ToIsabelle.satisfaction, ToIsabelle.restrict_expand, o.holds_iff]

end Boolean

namespace Scalar

def interpretation (base : TypeModel) : Interpretation fragment := ⟨types base, model base⟩

/-- Explicit applications of Num.integerFromNumeral, integerMinus and integerLess.
In particular the difference can be negative. -/
def negativeDifference (x y : Nat) : Elaboration.ClosedBool fragment :=
  let num (v : Nat) := Term.app (External.fromNumeral .integer).term (payload v)
  let diff := Term.app (.app (External.arithmetic .integer .minus).term (num x)) (num y)
  .app (.app (External.comparison .integer .lt).term diff) (num 0)

theorem negativeDifference_iff (x y : Nat) (base : TypeModel) :
    (negativeDifference x y).close.holds (interpretation base) ↔ x < y := by
  have eq : decide (Int.ofNat x - Int.ofNat y < 0) = true ↔ x < y := by simp; omega
  exact ⟨fun h => eq.mp (h Fin.elim0 (fun i => i.elim0)), fun h _ _ => eq.mpr h⟩

theorem hol4_negativeDifference (V : Family.Supply) (x y : Nat) (base : TypeModel) :
    Family.family.holds (interpretation base) (Family.sentence V (negativeDifference x y).close) ↔
      x < y :=
  (Family.sat_iff ..).trans (negativeDifference_iff x y base)

theorem isabelle_negativeDifference (x y : Nat) (base : TypeModel) :
    (ToIsabelle.translate (negativeDifference x y).close).holds
      (ToIsabelle.expand (interpretation base)) ↔ x < y := by
  rw [ToIsabelle.satisfaction, ToIsabelle.restrict_expand, negativeDifference_iff]

end Scalar
end Silmaril.Logic.Lem.Library
