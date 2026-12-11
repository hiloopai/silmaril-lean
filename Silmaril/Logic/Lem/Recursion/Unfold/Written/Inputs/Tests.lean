module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Read
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Targets
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Tests
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Guarded input check on the actual declaration, including an infinite run -/

namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs
open Core Library.Lists
open Lem.Standard.Denotation.Whole (inputLaw)
open scoped Shallow
set_option maxRecDepth 40000
variable (isa : Bool) {other : Unfoldr.Outside} (v : Unfoldr.Supply other)

/-- Check that the actual project has this recursive installation, then
exhibit an input that refutes its unguarded equation. -/
public theorem partial_project (δ : TyEnv 2) (x : State δ) :
    Source.Written.Curried.observe (C := contract (target isa)) (K := inputLaw Development.pinned (meaning (target isa)))
      (standardReader (Unfoldr.plan isa)) (Unfoldr.project isa v).development.files rfl =
        [([Unfoldr.key], true)] ∧
    ∃ h : Header (world isa) (scope isa) binding,
      let g := (Unfoldr.value isa v).apply
      Guarded h (variant isa).law (runtime isa) g ∧
        g δ (repeatState isa δ) x ≠ value h (variant isa).law (runtime isa) δ (g δ) (repeatState isa δ) x :=
  ⟨by cases isa <;> lem_rfl, guarded_only isa v δ x⟩

open Development Development.Target

public theorem hol4_guarded (C : Development.Contract (start false).frag)
    (same : ∀ M ∈ C.admitted, types false = M.types) (M : (Development.Signature.mk (start false) C).Model) :
    Expands (hol4 HOL4.FromLem.Family.generated) false v C M.val :=
  expands _ false v C (HOL4.FromLem.Family.lower_modelExpansive _) same M

public theorem isabelle_guarded (C : Development.Contract (start true).frag)
    (same : ∀ M ∈ C.admitted, types true = M.types) (M : (Development.Signature.mk (start true) C).Model) :
    Expands isabelle true v C M.val :=
  expands _ true v C ToIsabelle.modelExpansive same M

run_elab do
  for name in [``at_inputs, ``disjoint, ``recovers, ``lift, ``orderedReader, ``partial_project,
      ``target_value, ``hol4_guarded, ``isabelle_guarded] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs
