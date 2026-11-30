module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs
import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Administrative

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

private theorem compare {R S : Type} {p : Lowered R} {q : Lowered S} {tail : R → Lowered S}
    {control : p.Control ≃ q.Control} {result : R → S} {n : Nat}
    (iso : p.machine.ControlIso q.machine control result) (starts : control p.entry = q.entry)
    (total : ∀ a, (tail a).machine.SilentReturn (tail a).entry n (result a)) :
    (p.bind tail).MutuallySimulates q := by
  have h := Machine.compare_return_extension iso total p.entry
  simpa only [Lowered.MutuallySimulates, Lowered.Simulates, Lowered.bind, starts] using h

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {a b c : LetParIter.Tm ν Instr n} {A B C : SCType}

set_option backward.isDefEq.respectTransparency false in
theorem lower_swap (da : Parallel.Derivation Instr Γ β a A) (db : Parallel.Derivation Instr Γ β b B)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (LetParIter.Typing.swap (.par da db)) γ ρ).MutuallySimulates
      (lower (.par db da) γ ρ) := by
  simp only [LetParIter.Typing.swap, lower]
  refine compare (n := 2) (Machine.parallel_swap_iso (lower da γ ρ).machine (lower db γ ρ).machine) rfl ?_
  exact swap_tail γ ρ

set_option backward.isDefEq.respectTransparency false in
theorem lower_assoc (da : Parallel.Derivation Instr Γ β a A) (db : Parallel.Derivation Instr Γ β b B)
    (dc : Parallel.Derivation Instr Γ β c C) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (LetParIter.Typing.assoc (.par (.par da db) dc)) γ ρ).MutuallySimulates
      (lower (.par da (.par db dc)) γ ρ) := by
  simp only [LetParIter.Typing.assoc, lower]
  refine compare (n := 5) (Machine.parallel_assoc_iso (lower da γ ρ).machine (lower db γ ρ).machine
    (lower dc γ ρ).machine) rfl ?_
  exact assoc_tail γ ρ

set_option backward.isDefEq.respectTransparency false in
theorem lower_unitLeft (da : Parallel.Derivation Instr Γ β a A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (LetParIter.Typing.dropLeft (.par .unit da)) γ ρ).MutuallySimulates (lower da γ ρ) := by
  simp only [LetParIter.Typing.dropLeft, lower]
  exact compare (Machine.parallel_unit_left_iso (lower da γ ρ).machine) rfl
    (fun ua => Machine.SilentReturn.returning ua.2)

set_option backward.isDefEq.respectTransparency false in
theorem lower_unitRight (da : Parallel.Derivation Instr Γ β a A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (LetParIter.Typing.dropRight (.par da .unit)) γ ρ).MutuallySimulates (lower da γ ρ) := by
  simp only [LetParIter.Typing.dropRight, lower]
  exact compare (Machine.parallel_unit_right_iso (lower da γ ρ).machine) rfl
    (fun au => Machine.SilentReturn.returning au.1)

set_option backward.isDefEq.respectTransparency false in
theorem lower_letEta (da : Parallel.Derivation Instr Γ β a A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (.let₁ da LetParIter.Typing.newest) γ ρ).MutuallySimulates (lower da γ ρ) := by
  simp only [LetParIter.Typing.newest, lower]
  exact compare (Machine.ControlIso.refl (lower da γ ρ).machine) rfl Machine.SilentReturn.returning

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws
