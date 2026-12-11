module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Thms
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.Thms
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.Composition
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Thms
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Maybe
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Tests
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Tests
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Tests
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison.Thms
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison.Tests
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Thms
meta import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Defs
meta import Lean.Util.CollectAxioms

/-! # Failure cases and kernel dependencies of the readback checker -/

namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Lists

example : Directives.Linker.Output.moduleName .hol "ABC-x-Y" = "abc_x_Y" := by decide +kernel

-- Even when a parameter is absent from the result type, an equation
-- at one substitution cannot discharge the other occurrence.
private def phantom : Core.Fragment := ⟨fun _ => Unit⟩
private def instanceAt (A : Core.Ty 0) : Core.Ref phantom 0 := ⟨⟨1, .bool⟩, (), fun _ => A⟩
private def identities : phantom.SymbolEq := fun _ _ _ => some ⟨rfl⟩

example : (instanceAt .bool).type = (instanceAt .nat).type ∧
    Equation.covers identities [instanceAt .bool] [instanceAt .bool] ∧
    Equation.covers identities [instanceAt .bool] [instanceAt .nat] = false := by decide +kernel

-- A different selection, an unbound index, missing or ambiguous
-- occurrences, trailing symbols and a substituted proposition.
#guard [false, true].all fun isa =>
  let s := added isa
  let I := table isa
  let xs := addFields isa
  let q := claimFields isa
  (s.decode I (addFields (!isa))).isNone &&
  (s.decode I (xs.set 3 "addbits")).isNone &&
  (s.decode I (xs.map fun x => if x == "2" then "3" else x)).isNone &&
  (s.decode I (xs.map fun x => if x == "bool" then "nat" else x)).isNone &&
  -- Keep the header intact but change the imported constructor's domain.
  (s.decode I (xs.set (xs.idxOf "const" + 4) "nat")).isNone &&
  (s.decode I (xs.set (xs.idxOf "const" + 1) "Other")).isNone &&
  ((claim isa).decode I (q.take 5 ++ ["app", "true", "false"])).isNone &&
  (s.decode I (xs ++ ["true"])).isNone &&
  (s.decode { I with instances := [] } xs).isNone &&
  (s.decode { I with instances := consRef isa :: I.instances } xs).isNone &&
  (check isa s (fun _ => true) xs).isNone &&
  (validate s (retain isa) I (.id _) (fun _ _ => none) xs).isNone &&
  (check isa (claim isa) (select isa) (q.take 5 ++ ["true"])).isNone &&
  (check isa (claim isa) (select isa) (q.take (q.length - 2) ++ ["false", "true"])).isNone

-- A constructor equation does not justify its own inputs. Changing
-- profiles also changes the identity and position of the eliminator.
example {D : Core.TypeModel} (e : Options.X D ≃ Option Bool) (read : Instances D Options.fragment) :
    Equation.check Ground.symbolEq [Options.ref .present] [Options.mapStep e read] [Options.ref .map] = false := rfl

example {D : Core.TypeModel} (e : Order.X D ≃ ToIsabelle.Basic.Order.carrier.{0}.val)
    (read : Instances D Order.fragment) :
    Equation.check Ground.symbolEq Order.base (Order.steps e read false) [Order.ref .last] = false := rfl

-- Equality is shared at Bool, but keeps a separate option instance.
example : Joint.table.instances.length = 17 := by decide +kernel

example : Joint.table.slot ((Boolean.ref (.bin .equiv)).map Joint.boolMap) =
    Joint.table.slot ((Options.ref .equiv).map Joint.optionMap) := rfl

example : Joint.table.slot ((Options.ref .equiv).map Joint.optionMap) ≠
    Joint.table.slot ((Options.ref .eq).map Joint.optionMap) := by
  have eq := Joint.table.slot_eq_iff Joint.unique
    (Joint.options.mem (Options.ref .equiv) (by simp [Options.table]))
    (Joint.options.mem (Options.ref .eq) (by simp [Options.table]))
  exact fun h => (by decide +kernel : Joint.table.key ((Options.ref .equiv).map Joint.optionMap) ≠
    Joint.table.key ((Options.ref .eq).map Joint.optionMap)) (eq.mp h)

-- Two assignments to the same qualified negation cannot be realized
-- when one has the identity truth table.
private def requested (_ : Bool) := (Boolean.ref .neg).map Joint.boolMap
private def operation (b : Bool) : @Core.Val _ Core.TypeModel.unit Fin.elim0 (requested b).type :=
  if b then Bool.not else id

example : ¬ ∃ (Z : ((Isabelle.rooms.{0} Isabelle.HOL.axioms).obj (Joint.table.layout []).sign).Mod)
    (E : Lem.ToHOL.AtomEquiv Core.TypeModel.unit (Joint.table.layout []) Fin.elim0 Z.obj.as.object),
    ∀ i, Instances.ofSlots (Joint.table.binding []) E (requested i) = operation i := by
  rw [Ground.slots_realizable_iff Joint.table requested operation [] Joint.unique
    (fun _ => Joint.bools.mem _ (List.mem_cons_self ..))]
  intro ok
  have bad : Bool.not = id := eq_of_heq (ok true false rfl)
  cases congrFun bad false

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``ImportsTable.find_iff, ``agrees_sound, ``validate, ``Checked.source, ``Checked.unique, ``Checked.fields,
      ``Checked.hol4, ``Checked.compatible_iff, ``Checked.hol4_local_iff, ``Checked.ofImports,
      ``Checked.isabelle, ``Checked.isabelle_claim, ``linked, ``located, ``occurrence, ``addCert, ``firstCert, ``claimCert,
      ``swap_rejected, ``holAdd, ``holFirst, ``holClaim, ``Lists.compatible_iff, ``local_check,
      ``hol4_add, ``hol4_claim, ``hol4_model, ``constructor_equation, ``projection_equation,
      ``isabelle_add, ``isabelle_claim,
      ``validateSymbols, ``Checked.mappedValue, ``mixed_model, ``Checked.hol4_mixed, ``Checked.mixed_local_iff,
      ``Checked.hol4_mixed_claim, ``equalityAt?, ``transferSlots, ``Checked.isabelle_inline, ``Checked.inline_local_iff,
      ``Checked.isabelle_inline_claim, ``Curry.linked, ``Curry.sites, ``Curry.curryCert, ``Curry.testCert, ``Curry.claimCert,
      ``Curry.swap_rejected, ``Curry.reverse_rejected, ``Curry.self_rejected, ``Curry.instance_rejected,
      ``Curry.distinctCert, ``Curry.holDistinct, ``Curry.wrong_name, ``Curry.expansion_needed, ``Curry.matches_iff,
      ``Curry.holds, ``Curry.hol4_model, ``Curry.hol4_claim, ``Curry.hol4_witness,
      ``Curry.isabelle_model, ``Curry.isabelle_claim,
      ``imports_eq_mixedTable, ``mixedSymbolEq, ``Equation.covers_subset, ``Equation.holds_iff, ``Equation.discharge,
      ``Checked.mixedStep, ``Checked.inlineStep, ``Curry.hol_wrong_instance, ``Curry.hol_forward_rejected,
      ``Curry.isa_wrong_instance, ``Curry.isa_forward_rejected, ``Curry.hol4_equations, ``Curry.isabelle_equations,
      ``Subject.fields, ``checkExpansion, ``Expanded.fields, ``eval_expansions, ``Expanded.value, ``Expanded.ordered,
      ``Expanded.mixedStep, ``Expanded.inlineStep, ``Curry.mixed_composition, ``Curry.inline_composition,
      ``Expanded.hol4, ``Expanded.hol4_mixed, ``Expanded.isabelle_claim, ``Equation.ofUnique, ``Equation.slotLaw, ``Equation.namedLaw,
      ``Equation.method, ``Equation.comparator, ``Equation.variant_holds, ``Equation.nothing, ``Equation.just, ``Equation.ordering,
      ``Comparison.listStep, ``Comparison.hol4Step, ``Comparison.selected_iff, ``Boolean.realizes,
      ``Subject.resolved, ``Subject.uses, ``Equation.check_read, ``Equation.byCases, ``Instances.hol4_iff,
      ``ClaimTable.accepts_observation, ``claims_hold, ``obligations_hold,
      ``ClaimTable.observed, ``ClaimTable.holds_of_batch, ``Instances.representation, ``ClaimTable.result?, ``ClaimTable.ordered, ``ClaimTable.hol4_iff, ``ClaimTable.isabelle_iff,
      ``ClaimTable.canonical_hol4_iff, ``ClaimTable.hol4_ordered_iff, ``ClaimTable.isabelle_ordered_iff,
      ``Equation.slice_iff, ``Equation.check_slice, ``ClaimTable.hol4_slice_iff, ``ClaimTable.isabelle_slice_iff,
      ``Branch.fields_eq, ``Branch.resolved, ``ImportsTable.name_slot, ``ImportsTable.consistent, ``Instances.ofSlots_ok,
      ``Instances.ofSlots_eq, ``ImportsTable.isabelle_exists,
      ``HOL4Batch.realizable_iff, ``Ground.slots_realizable_iff, ``Joint.available, ``Joint.hol4,
      ``ImportsTable.slot_eq_iff, ``ImportsTable.Placement.sentence_iff, ``ImportsTable.Placement.equation_iff,
      ``Joint.unique, ``Joint.bool_ok, ``Joint.order_ok, ``Joint.option_ok,
      ``Ground.hol4_equations_iff, ``Ground.isabelle_equations_iff, ``Ground.realize, ``ClaimTable.Observation.domains,
      ``ClaimTable.hol4_branches_iff, ``ClaimTable.isabelle_branches_iff,
      ``Options.exists_model, ``Options.available, ``Options.consistent, ``Options.specifies, ``Options.declared_iff,
      ``Order.exists_model, ``Order.available, ``Order.consistent, ``Order.specifies, ``Order.declared_iff,
      ``Options.hol4_iff, ``Order.hol4_iff, ``Options.reader?, ``Options.eq_iff, ``Options.steps, ``Options.covers, ``Order.reader?, ``Order.steps, ``Order.covers,
      ``Boolean.result?, ``Boolean.hol4_iff, ``Boolean.isabelle_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do throwError "{decl} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
