module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Chain.Defs
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Chain

/-! # Joint meaning of a dependency-checked sequence -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Equation

open Core

variable {F : Fragment} {ok : Ref F 0 → Prop}
  {eq : F.SymbolEq} {imports goal : List (Ref F 0)} {ds : List (Equation ok)}

theorem check_subset (h : check eq imports ds goal) {xs} (sub : xs ⊆ goal) : check eq imports ds xs :=
  Proofs.check_subset h sub

/-- One schedule for a whole import table covers every read from it. -/
theorem check_read {a t reg w fs} {b : Elaboration.Build t reg w fs} {s : Subject b a}
    {I : ImportsTable F} {v : Term F Fin.elim0 a} {xs} (e : s.decode I xs = some v)
    (h : check eq imports ds I.instances) : check eq imports ds (Lem.ToHOL.refs v) :=
  check_subset h (s.uses e)

/-- The shortened schedule succeeds exactly when the initial table
covers its unresolved references, even if the original table contains
ill-ordered rows outside the slice. -/
theorem slice_iff :
    let s := slice eq ds goal
    check eq imports s.2 goal ↔ covers eq imports s.1 :=
  Proofs.slice_spec.2.2

/-- From a successful schedule, keep just the equations and initial
instances reached by walking backwards from the requested references. -/
theorem check_slice (h : check eq imports ds goal) :
    let s := slice eq ds goal
    s.1 ⊆ imports ∧ s.2 ⊆ ds ∧ check eq s.1 s.2 goal :=
  Proofs.check_slice h

/-- Once the imports agree, the native equations hold exactly when
all their declared instances and the requested observations agree. -/
theorem holds_iff (h : check eq imports ds goal) (base : ∀ r ∈ imports, ok r) :
    (∀ d ∈ ds, d.holds) ↔ (∀ d ∈ ds, ok d.lhs) ∧ ∀ r ∈ goal, ok r :=
  Proofs.holds_iff h base

/-- Supply the leaf obligations for a checked assertion or expression. -/
theorem discharge (h : check eq imports ds goal) (base : ∀ r ∈ imports, ok r)
    (laws : ∀ d ∈ ds, d.holds) : ∀ r ∈ goal, ok r :=
  ((holds_iff h base).mp laws).2

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Equation
