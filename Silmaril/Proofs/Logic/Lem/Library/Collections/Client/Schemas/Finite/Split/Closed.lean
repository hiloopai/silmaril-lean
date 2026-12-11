module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Thms
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Closed.Read
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Sound

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Proofs
open Core Elaboration Literals Equations Enumeration Comprehension Iteration
variable {w : World} {a b : Ty 0} (on : w.rules.isSome)

include on

theorem pair_value (x : Closed w a) (y : Closed w b) :
    value (pair x y) = (value x,value y) := by
  let _ := w.types
  simp only [value, pair, Term.value, Term.eval, Term.eval_map, w.dataLaw on]
  rfl

theorem strict_value (D : Closed w (ord a)) (gt : Bool) :
    value (strict D gt) = if gt then (value D).2.2.2.1 else (value D).2.1 :=
  strict_eval on Fin.elim0 _ D gt

theorem weak_value (D : Closed w (ord a)) : value (weak D) = (value D).2.2.1 := by
  let _ := w.types
  exact Classes.Dictionary.project_eval w.runtime Fin.elim0 _ _ (w.dataLaw on) (ts := fields a) D 2

theorem method_value (l : Less w) (g : Greater l) (gt : Bool) (A B : Closed w (ord element)) :
    value (method l g gt A B) =
      ordered gt (value (strict A false)) (value (weak A)) (value (strict B false)) := by
  erw [strict_value on, strict_value on, weak_value on]
  funext x y
  cases gt
  · exact less_eq on (atType w element) (value A) (value B) x y l
  · exact greater_eq on (atType w element) (value A) (value B) x y g

variable (h : Carriers w.types) {L : LogicLib w} {k : Codec w} {Q : Full w} {F : Filter L k Q}
  (z : Closed w .bool) (D : Closed w (ord a)) (p : Closed w a) (s : Closed w (set a))

omit on in
private theorem filtered (xs ys : List (Ground w a)) (R : Ground w a → Bool) (y : Closed w (set a))
    (X : Members h s xs) (Y : Members h y ys) :
    w.runtime _ F.sym (atType w a) (value z) R (value s) = value y ↔ xs.filter R ⊆ ys ∧ ys ⊆ xs.filter R := by
  erw [← (Sets.Iteration.carrier h (atType w a)).injective.eq_iff]
  change h.elts (atType w a) Var _ = h.elts (atType w a) Var (value y) ↔ _
  erw [filter_spec, X, Y]
  have eq : {x ∈ {x | x ∈ xs} | R x = true} = {x | x ∈ xs.filter R} :=
    Set.ext fun _ => List.mem_filter.symm
  erw [eq, le_antisymm_iff]; rfl

theorem result (u : Checked F) (y v : Closed w (set a))
    (xs ys vs : List (Ground w a)) (X : Members h s xs) (Y : Members h y ys) (V : Members h v vs)
    (lt gt : Ground w a → Ground w a → Bool) (pivot : Ground w a)
    (l : value (strict D false) = lt) (g : value (strict D true) = gt) (e : value p = pivot) :
    value (call u z D p s) = value (pair y v) ↔
      (xs.filter (gt pivot) ⊆ ys ∧ ys ⊆ xs.filter (gt pivot)) ∧
      (xs.filter (lt pivot) ⊆ vs ∧ vs ⊆ xs.filter (lt pivot)) := by
  erw [strict_value on] at l g
  change (value D).2.1 = lt at l
  change (value D).2.2.2.1 = gt at g
  erw [pair_value on]
  change w.runtime _ u.sym (atType w a) (value z) (value D) (value p) (value s) = _ ↔ _
  erw [split_eq on, Prod.mk.injEq, l, g, e]
  exact and_congr (filtered h z s xs ys _ _ X Y) (filtered h z s xs vs _ _ X V)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Proofs
