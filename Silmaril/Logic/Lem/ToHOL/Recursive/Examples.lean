module

public import Silmaril.Logic.Lem.ToHOL.Recursive.Thms
public import Silmaril.Logic.Lem.Recursion.Examples

/-! # Total, partially defined and inconsistent groups in the sequent rooms -/

public section

namespace Silmaril.Logic.Lem.ToHOL.Recursive.Examples

open Core Recursion Recursion.Examples

attribute [local instance] TypeModel.unit

open Suffix in
/-- A polymorphic structural certificate works across all old models. -/
theorem suffix_conservative (ps : Set (Sentence builtins)) (q : Sentence builtins) :
    (Core.plain.room builtins).Entails ps q ↔
      (family.plain.room (target builtins sig)).Entails (equations group ∪ old sig '' ps) (old sig q) :=
  Recursive.entails_iff group ps q fun M _ => group.structural_total Suffix.checked M.terms

open Ackermann in
example : ∀ e ∈ equations group,
    family.holds ⟨TypeModel.unit, (group.extendWF model order decreases).sum builtinModel⟩ e :=
  (equations_iff group _).mpr (group.extendWF_valid model order decreases)

/-- On positive inputs this loop diverges. Any uniform completion validates
its tail equations, so adding them preserves the old consequences. -/
theorem tail_conservative (ps : Set (Sentence Data.fragment)) (q : Sentence Data.fragment) :
    (Core.plain.room Data.fragment).Entails ps q ↔
      (family.plain.room (target Data.fragment loopSig)).Entails
        (equations (loop false) ∪ old loopSig '' ps) (old loopSig q) :=
  entails_iff_of_expansion _ ps q fun M _ =>
    letI := M.types
    ⟨⟨M.types, _⟩, rfl, loop_tail.valid M.terms (fun δ a => (a.denote δ).point)⟩

/-- Inserting a successor after the recursive call rules out every
solution over the intended data model. -/
theorem loop_no_expansion (N : Model (Data.fragment.sum loopSig.fragment))
    (h : N.reduct Hom.left = Data.model) :
    ¬ ∀ e ∈ equations (loop true), family.holds ⟨TypeModel.unit, N.sum builtinModel⟩ e :=
  fun he => loop_impossible N h ((equations_iff _ N).mp he)

end Silmaril.Logic.Lem.ToHOL.Recursive.Examples
