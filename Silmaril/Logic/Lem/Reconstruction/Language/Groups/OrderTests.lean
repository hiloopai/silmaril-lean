module

import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Ordered
import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe.Defs
meta import Lean.Util.CollectAxioms

/-! # Written orders in the mixed clause matrix and equal-carrier controls -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.OrderTests
open Core
open Recursion.HigherOrder.Mutual.Sized.Tick (header notes)
open Recursion.HigherOrder.Mutual.Sized.Ordered.Probe (group scope)

private abbrev mixed := Sized.ofOrdered group (by decide)

example (i : Fin 2) : mixed.spec i = header.spec i := rfl
example (i : Fin 2) : (Members.sized mixed).Promised {numeric := notes} scope header.name i :=
  Sized.ofOrdered_promised group (by decide) _ rfl i
example : (mixed.order.pick 1 (0 : Fin 2)).val = 1 := rfl

/-- Both methods have type 'a → bool. Their classes are distinct. -/
private abbrev req (c : String) : Classes.Requirement 1 :=
  ⟨⟨[c], [("test" ++ c, .arr (.param 0) .bool)], false⟩, 0⟩

private abbrev needs (i : Fin 2) :=
  [if i = 0 then req "A" else req "B", if i = 0 then req "B" else req "A"]

private abbrev declarations : Requirements ["a"] 2 where
  needs := needs
  order.first := 0
  order.pick i := if i = 0 then Equiv.refl (Fin 2) else Equiv.swap (0 : Fin 2) 1
  order.same := by decide +kernel
  nonempty := by decide

example : (req "A").goal.dict = (req "B").goal.dict := rfl

theorem identity_rejected (o : Order (fun i => (needs i).length) (fun i => (needs i).get))
    (first : o.first = 0) : (o.pick 1 (0 : Fin 2)).val ≠ 0 := by
  intro wrong
  have eq := o.same 1 (0 : Fin 2)
  simp only [List.get_eq_getElem, wrong, first] at eq
  exact (show req "A" ≠ req "B" by decide +kernel) eq

private abbrev perm := declarations.permutation (fun _ => .bool) 1
private abbrev δ : TyEnv 1 := fun _ => ⟨Unit, ()⟩
private abbrev dict (b : Bool) : (Unit → Bool) × Bool := (fun _ => b, true)
private abbrev left : ((Unit → Bool) × Bool) → ((Unit → Bool) × Bool) → Bool := fun x _ => x.1 ()

theorem returns_B :
    perm.values (D := .unit) (a := .bool) δ left (dict false) (dict true) = true ∧
      left (dict false) (dict true) = false := ⟨rfl, rfl⟩

run_cmd do
  for n in [``identity_rejected, ``returns_B, ``Permutation.observe, ``Permutation.ref_value,
      ``Sized.ofOrdered_promised, ``Sized.forward, ``Sized.public_refs, ``Requirements.public_refs] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.OrderTests
