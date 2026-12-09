module

public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Lift.Defs
public import Silmaril.Semantics.ITree.Signature.Map.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Semantics.ITree.Lift

/-! # Weak region runs commute with mapping atoms, across universes

- `region_map`: suppose `instr'` on mapped values is the mapped `instr`,
  i.e. `instr' op (v.map f) = mapTree (Value.map f) (instr op v)`. Then the
  weak interaction tree of a region under `instr'`, in the mapped
  environment, is the mapped tree of the original run. Events, requests and
  replies are unchanged. Only result values move.
- `region_lift`: the case `f = ULift.up` with
  `instr' = liftPrim ULift.up ULift.down instr`. A primitive on a small
  carrier `α` runs over the lifted carrier `ULift α` in the next universe,
  which the named RTL runner (`treeModel`) requires.
- `mapTree_down_up` and `mapTree_up_injective`: lowering inverts lifting.
  Equality of lifted runs is therefore equivalent to equality of the
  original runs, and can be tested downstairs.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Semantics.Interaction

open Silmaril.Elgot.ITree

universe u v w x

theorem region_map' {F : Type w → Type w} {Φ : Type x} {α : Type u} {β : Type v} (f : α → β)
    {instr : Primitive F Φ α} {instr' : Primitive F Φ β}
    (h : ∀ op v, instr' op (v.map f) = mapTree (Value.map f) (instr op v)) (r : Region Φ) (env : Env α) :
    region instr' (fun i => (env i).map f) r = mapTree (mapTransfer f) (region instr env r) :=
  region_map f h r env

variable {F : Type w → Type w} {Φ : Type v} {α : Type u}

/-- **Runs at the lifted carrier are lifted runs.** -/
theorem region_lift' (instr : Primitive F Φ α) (env : Env α) (r : Region Φ) :
    region (liftPrim ULift.up.{u + 1} ULift.down instr) (fun i => (env i).map ULift.up) r =
      mapTree (mapTransfer ULift.up) (region instr env r) :=
  region_lift instr env r

theorem mapTree_down_up' (t : Tree F (Transfer α)) :
    mapTree (mapTransfer ULift.down) (mapTree (mapTransfer (ULift.up.{u + 1})) t) = t :=
  mapTree_down_up t

theorem mapTree_up_injective' {t t' : Tree F (Transfer α)}
    (h : mapTree (mapTransfer (ULift.up.{u + 1})) t = mapTree (mapTransfer (ULift.up.{u + 1})) t') : t = t' :=
  mapTree_up_injective h

end Silmaril.Isotope.LambdaSSA.Semantics.Interaction
