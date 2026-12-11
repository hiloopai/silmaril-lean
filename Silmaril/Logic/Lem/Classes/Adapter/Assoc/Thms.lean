module

public import Silmaril.Logic.Lem.Classes.Adapter.Assoc.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Assoc
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The interpreted first match in the original OCaml Light lookup -/

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Assoc
open Core Library.Lists.Equality
open Recursion.Spine.Ordered.Qualified.Lists (Dict select selected target supply)
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

variable (isa inlineEq : Bool)

theorem linked :
    Standard.linkSources (target isa) (sources inlineEq) (supply inlineEq) = .ok (program isa inlineEq) :=
  (input inlineEq).standardWith_ok _

/-- The only assumption in the qualified scheme is Basic_classes.Eq on the key. -/
theorem inferred : (lookup isa inlineEq).key = key ∧
    (context isa inlineEq).qualified.lookup key = some signature := by
  cases isa <;> cases inlineEq <;> constructor <;> lem_rfl

/-- Instantiating the grouped interface preserves the binary entry
even when either parameter is itself a flat or nested tuple. -/
theorem grouped {n} (a b : Ty n) :
    ((schemeAt (context isa inlineEq) (names isa inlineEq) key signature.plain).map
      fun t => t.val.val.subst (args₂ a b)) =
      some (.arr a (.arr (.list (.prod a b)) (Library.Structural.Maybe.ty b))) := by
  cases isa <;> cases inlineEq <;> lem_rfl

variable (δ : TyEnv 2) (d : Dict (δ 0).carrier) (k : (δ 0).carrier)
  (xs : List ((δ 0).carrier × (δ 1).carrier))

/-- Both carrier assignments and the dictionary are arbitrary.
The probe is the left operand, including for asymmetric methods. -/
theorem value :
    (lookup isa inlineEq).apply δ d k xs =
      rep isa inlineEq δ (lookupBy (select isa inlineEq (fun _ => δ 0) d) k xs) :=
  Proofs.value ..

theorem first_hit (a : (δ 0).carrier) (v : (δ 1).carrier) (ys : List ((δ 0).carrier × (δ 1).carrier))
    (earlier : ∀ p ∈ xs, select isa inlineEq (fun _ => δ 0) d k p.1 = false)
    (hit : select isa inlineEq (fun _ => δ 0) d k a = true) :
    (lookup isa inlineEq).apply δ d k (xs ++ (a, v) :: ys) = rep isa inlineEq δ (some v) := by
  rw [value]
  exact congrArg (rep isa inlineEq δ) (Proofs.firstHit _ k a v xs ys earlier hit)

theorem nothing_iff :
    (lookup isa inlineEq).apply δ d k xs = rep isa inlineEq δ none ↔
      ∀ p ∈ xs, select isa inlineEq (fun _ => δ 0) d k p.1 = false := by
  rw [value]
  exact (rep isa inlineEq δ).injective.eq_iff.trans (Proofs.miss _ k xs)

/-- For the explicit equality inline, ordinary association-list lookup
agrees at every dictionary. -/
theorem structural [DecidableEq (δ 0).carrier] :
    (lookup isa true).apply δ d k xs = rep isa true δ (xs.lookup k) := by
  rw [value, lookup_eq (selected isa (fun _ => δ 0) d)]

end
end Silmaril.Logic.Lem.Classes.Adapter.Assoc
