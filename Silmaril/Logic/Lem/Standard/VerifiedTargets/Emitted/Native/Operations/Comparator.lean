module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Steps
public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Thms
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Comparator

/-! # Using a checked dictionary comparison in a larger HOL4 plan -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core HOL4.FromLem Basic.Lowering

variable {ss} {d : Standard.Linked .hol ss} {O : HOL4.TypeOps}
  {S S' : HOL4.Signature O} {p : Mapping.Plan} {B : HOL4.FromLem.Library O}
  {k : Elaboration.Key} {n : Nat} {a : Ty n} {neg : Bool} (f : HOL4.FreshName S)
  (c : Comparator.Checked d a k f.key neg)
  (u : Mapping.Visible p d.development.world B S' (Comparator.scheme a))
  (key : u.route.source = k) (name : u.route.target = f.key)
  (inc : (Comparator.declaration a B f neg u.covers).target ≤ S')
  (args : Fin n → Ty 0) {N : HOL4.Model S'}
  (std : @HOL4.FromLem.Standard _ d.development.world.types B N.families)

include c key name std in
theorem comparator_iff :
    let D := Comparator.declaration a B f neg u.covers
    let τ := fun i => (ty B (args i)).subst Fin.elim0
    (D.equation τ).closed (N.reduct inc) = true ↔
      Required N Fin.elim0 (Ref.mk (F := fragment p d.development.world B S') _ (.named u) args) :=
  Proofs.comparator_iff f c u key name inc args std

/-- The native kernel comparison has no user constants on its RHS.
All other routes of the surrounding plan remain available. -/
def Equation.comparator : Equation (F := fragment p d.development.world B S') (Required N Fin.elim0) where
  lhs := ⟨_, .named u, args⟩
  uses := []
  holds := ((Comparator.declaration a B f neg u.covers).equation
    (fun i => (ty B (args i)).subst Fin.elim0)).closed (N.reduct inc) = true
  local_iff _ := comparator_iff f c u key name inc args std

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
