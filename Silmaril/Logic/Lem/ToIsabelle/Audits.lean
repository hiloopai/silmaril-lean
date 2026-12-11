module

import Silmaril.Logic.Isabelle.HOL.Shallow.Examples
import Silmaril.Logic.Isabelle.HOL.Native.Examples
import Silmaril.Logic.Lem.ToIsabelle.Basic.Functions.Inline
import Silmaril.Logic.Lem.ToIsabelle.Basic.Thms
import Silmaril.Logic.Lem.ToIsabelle.Boolean.Adapter
import Silmaril.Logic.Lem.ToIsabelle.Boolean.Parsed
import Silmaril.Logic.Lem.ToIsabelle.Quantifiers
import Silmaril.Logic.Lem.ToIsabelle.Examples
import Silmaril.Logic.Lem.ToIsabelle.Parsed.Thms
import Silmaril.Logic.Lem.ToIsabelle.ParsedRelation.Thms
import Silmaril.Logic.Lem.ToIsabelle.Groups
import Silmaril.Logic.Lem.ToIsabelle.Maybe.Thms
import Silmaril.Logic.Lem.ToIsabelle.Basic.Order
meta import Silmaril.Logic.Lem.ToIsabelle.Basic.Order
import Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Linked
meta import Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Linked
import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Readback
import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Matches
import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Refusals
import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Instances
import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Equivalence
import Silmaril.Logic.Lem.ToIsabelle.Maps
import Silmaril.Logic.Lem.ToIsabelle.Tuple.Example
meta import Silmaril.Logic.Lem.ToIsabelle.Tuple.Example
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.ToIsabelle.Basic.Congruence
meta import Silmaril.Logic.Lem.ToIsabelle.Basic.Extensionality
meta import Silmaril.Logic.Lem.ToIsabelle.Basic.Inline.Defs
meta import Lean.Util.CollectAxioms

/-! Transitive Lean axiom checks for the Isabelle/HOL bridge. -/

namespace Silmaril.Logic.Lem.ToIsabelle

-- Exercise proof construction and inspect its exact object conclusion without a model.
namespace Basic
open Example Isabelle.HOL.Native HOLLight

private def isSubstitution {S : Institution.Metatheory.HolSig} {P H p}
    (d : Isabelle.Derivation.Proof (theory.obj S) P [] H p) : Bool :=
  match d with
  | .substEq .. => true
  | _ => false

-- Construct the extensionality proof without interpreting a function space.
#guard
  let t := Ty.arr .bool .bool
  let s : HOLLight.Scheme := ⟨0, cmpTy t⟩
  let S : Institution.Metatheory.HolSig := ⟨⟨[], [s]⟩⟩
  let wf : s.WellFormed [] := by repeat constructor
  let h : HasType S.sig [] (.const (.user 0 [])) (cmpTy t) :=
    .const (.user (s := s) rfl wf rfl (by simp))
  isSubstitution (extProof (S := S) h)

#guard isSubstitution proof

#guard
  let a := Ty.var 0
  let b := Ty.var 1
  let pair := Tm.lam a (.lam b (.lam a (.lam b
    (andTerm (.equal a (.bvar 1) (.bvar 3)) (.equal b (.bvar 0) (.bvar 2))))))
  let f := pair.app (.fvar 2 a)
  match result.formula with
  | .trueprop t => t == .equal (Product.predTy a b) (f.app (.fvar 1 b)) (f.app (.fvar 0 b))
  | _ => false

end Basic

namespace Basic.Inline

private abbrev symbols : Core.Fragment := ⟨fun _ => Bool⟩
private def names : symbols.SymbolEq := .ofDecidable (fun _ => inferInstance)

-- The first comparison is another instance of the same symbol. The
-- last function uses a different symbol at exactly the selected type.
private def mixed : Core.Term symbols (fun _ : Fin 1 => Core.Ty.bool (n := 0)) .bool :=
  let c : Core.Ref symbols 0 := ref true .bool
  .app (.app (.global (ref true (.arr .bool .bool))) (.app (.global c) (.var 0)))
    (.app (.global (ref false .bool)) (.app (.app (.global c) (.var 0)) (.var 0)))

#guard
  let x := HOLLight.Tm.fvar 0 .bool
  (checked names true .bool mixed).term ==
    .app (.app (.const (.user 0 [])) (.app (.const (.eq .bool)) x))
      (.app (.const (.user 1 [])) (.equal .bool x x))

#guard (binding .unknown true .bool mixed).refs.length == 4

end Basic.Inline

namespace Basic
open scoped Silmaril.Logic.Lem.Shallow

-- Resolve the same source files under the standard policy, keeping
-- the full predicate interpretation abstract throughout the check.
private def resolves (q : (D : Core.TypeModel) → Standard.Predicates D) : Bool :=
  match Standard.linkFiles .isabelle Functions.files.val (some q) with
  | .error _ => false
  | .ok ⟨p, dev⟩ =>
    let d := Standard.Linked.mk p ⟨Functions.files.val, Functions.files.property, dev⟩
    (structural? d).isSome && (structural? d ["Eta", "coincides"]).isNone

example (q : (D : Core.TypeModel) → Standard.Predicates D) : resolves q = true := by lem_rfl

end Basic

namespace Tuple
open Standard.VerifiedTargets

private def firstOnly {ss} (p : Standard.Linked .isabelle ss) : Bool :=
  (check? p .fst).isSome && (check? p .snd).isNone

#guard firstOnly Example.corpus

#guard (Emitted.read (table (Example.instances ++ Example.instances)) Example.header .bool Example.fields).isNone

#guard
  let short := Example.fields.map (fun s => if s == "prod.fst" then "fst" else s)
  (Emitted.read (table Example.instances) Example.header .bool short).isNone

end Tuple

private def variants (order opt : String) : Option (Bool × Bool) := do
  let .ok p := Standard.linkSources .isabelle [("basic_classes.lem", "type ordering = " ++ order),
    ("maybe.lem", "type maybe 'a = " ++ opt)] | none
  return ((Variant.exports? p Basic.Order.schema).isSome, (Variant.exports? p Library.Structural.Maybe.schema).isSome)

#guard variants "LT | EQ | GT" "Nothing | Just of 'a" == some (true, true)
#guard variants "LT | GT | EQ" "Nothing | Just of 'a" == some (false, true)
#guard variants "LT | EQ | GT" "Nothing | Just of bool" == some (true, false)

-- A joint declaration is still visible at its lexical path after a module closes.
#guard
  let src := "module Inner = struct type a = A of b and b = B | Next of a end"
  match Standard.linkSources .isabelle [("nest.lem", src)] with
  | .error _ => false
  | .ok d =>
    d.prepared.groups.families.any fun f =>
      f.schema.header.modulePath == ["Nest", "Inner"] &&
      (Variant.Regular.simultaneous? d (fun _ => f.schema)).isSome

open Isabelle.HOL

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``Shallow.Quote.valid_iff, ``Shallow.Quote.sound, ``Shallow.holds_close,
    ``Shallow.Examples.eqTrue_valid, ``ty_inj, ``Frame.valid, ``encode, ``frame_map, ``fits,
    ``Frame.Fits.typed, ``Frame.Fits.denote, ``Frame.Fits.eval_iff, ``Frame.Fits.trueprop_iff,
    ``Frame.Fits.equal_application_iff, ``Frame.Fits.valid_equation_iff, ``Frame.instanceModel_map,
    ``comorphism, ``modelExpansive, ``entails_iff, ``value_eq, ``Declaration.equation_iff,
    ``extension_iff, ``decode_extend, ``extend_encode, ``entails_defined_iff, ``holds_of_derives,
    ``entails_of_room, ``entails_of_derives, ``Examples.keep_defined, ``Examples.selected_value,
    ``Examples.selected_valid, ``Examples.agrees, ``Examples.specialize, ``Examples.specialized,
    ``Examples.premise_satisfiable, ``Examples.conclusion_refutable, ``Examples.different_points,
    ``encode_native, ``Frame.Fits.represents, ``expansion_reduct, ``ToIsabelle.fromHOL_expansive,
    ``viaHOL_expansive, ``viaHOL_sentence, ``lower_expansive, ``nativePresentation_expansive,
    ``open_names, ``valid_compare, ``viaHOL_iff, ``viaHOL_entails_iff, ``validated_iff,
    ``entails_of_sequent_proof, ``comparison_iff, ``clause_translation, ``recursive_extension,
    ``predicate_value, ``query_iff, ``Examples.parity_unique, ``Examples.parity_exists,
    ``Examples.nominal_nat, ``Examples.multiplication_iff, ``world_extend, ``claim_valid_iff,
    ``claim_of_derives, ``Parsed.certificate, ``Parsed.verified, ``viaHOL_eq_lowerVia,
    ``equation_compare, ``represented_valid, ``represented_equation, ``entails_of_realizable_proof,
    ``check_query_iff, ``check_represented_iff, ``check_valid_iff, ``ParsedRelation.verified,
    ``Isabelle.HOL.Native.models_iff, ``Isabelle.HOL.Native.inclusion_isIso,
    ``Isabelle.HOL.Native.entails_iff, ``Isabelle.HOL.Native.sound, ``Isabelle.HOL.Native.description_if,
    ``Isabelle.HOL.Native.atomize_all, ``Isabelle.HOL.Native.bool_eq_iff,
    ``Isabelle.HOL.Native.Examples.complement_valid, ``Isabelle.HOL.Native.selection,
    ``Boolean.installed_eval, ``Boolean.primitive_eval, ``Boolean.conditional_eval, ``Boolean.inline?, ``Boolean.applied_iff,
    ``Boolean.Inlined.compare, ``Boolean.Inlined.extended_iff, ``Boolean.Inlined.runtime_iff,
    ``Boolean.Inlined.transfer, ``Boolean.Example.inequivalent,
    ``Boolean.Example.proof, ``Boolean.Example.verified_import, ``all_eval, ``every_eval,
    ``someWhere_eval, ``singleton_eval, ``singleton_eval_of_embedding,
    ``Isabelle.HOL.Native.argCong, ``Isabelle.HOL.Native.Product.domainQuote,
    ``Isabelle.HOL.Native.Product.equiv, ``Isabelle.HOL.Native.Product.pair_def,
    ``Isabelle.HOL.Native.Product.outside, ``Isabelle.HOL.Native.Product.all_iff,
    ``Isabelle.HOL.Native.Product.ex_iff, ``Basic.equal_eval, ``Basic.eqConst_iff,
    ``Basic.selected_iff, ``Basic.compare_iff, ``Basic.pair_eval, ``Basic.fst_eval, ``Basic.snd_eval,
    ``Basic.pairByQuote, ``Basic.pairBy_eq_iff, ``Basic.Example.proved, ``Basic.Example.result_iff,
    ``Basic.installed_eval, ``Basic.installed_compare, ``Basic.pairBy_value, ``Basic.pairBy_eval,
    ``Basic.Example.Checked.products, ``Basic.Example.Checked.via,
    ``Basic.Example.pair_unavailable, ``Basic.Example.eq_realized, ``Basic.Example.eqRef_iff,
    ``Basic.Example.not_eq, ``Basic.Example.methods_eval, ``Basic.Example.sameRight_iff,
    ``Basic.Example.sameRight_of_eq, ``Basic.Example.pairTest_holds, ``Basic.Example.extTest_holds,
    ``Basic.equation_iff, ``Basic.equation_valid, ``Basic.extProof, ``Basic.ext_valid, ``Basic.of_pointwise,
    ``Basic.Functions.linked_ok, ``Basic.Functions.syntax_eq, ``Basic.Functions.realized, ``Basic.Functions.retained,
    ``Basic.Functions.independent, ``Basic.Functions.emitted, ``Basic.Functions.coincides_iff, ``Basic.Functions.outcomes,
    ``Basic.Inline.residual, ``Basic.Inline.denote, ``Basic.Inline.valid_iff, ``Basic.Inline.compare,
    ``Basic.structural?, ``Basic.Inline.named, ``Basic.Inline.of_proof,
    ``Basic.Functions.noSlots, ``Basic.Functions.emitted_native, ``Basic.Functions.native_value,
    ``Tuple.agrees_eq, ``Tuple.agrees_pair, ``Tuple.agrees_of_body, ``Tuple.check?, ``Tuple.imports?,
    ``Tuple.Op.Agrees.instance_eq, ``Tuple.Imports.reduct, ``Tuple.Imports.encodes,
    ``Tuple.pair_iff, ``Tuple.fst_eq, ``Tuple.snd_eq, ``Tuple.curry_eq, ``Tuple.uncurry_eq,
    ``Tuple.Law.native_holds, ``Tuple.Law.qualified_iff, ``Tuple.compareLaw?, ``Tuple.Match.proved,
    ``Tuple.Match.iff, ``Tuple.Match.represented_iff, ``Tuple.represent, ``Tuple.value_eq,
    ``Tuple.Imports.native_value, ``Tuple.claim_iff,
    ``Tuple.Example.linked, ``Tuple.Example.realized, ``Tuple.Example.emitted, ``Tuple.Example.result,
    ``Tuple.Example.outcomes, ``Tuple.Example.decoded, ``Tuple.Example.client?, ``Tuple.Example.transferred,
    ``Basic.Example.extTest_compare, ``Basic.Example.counter_invalid,
    ``Isabelle.HOL.Native.Optional.rep_injective, ``Isabelle.HOL.Native.Optional.cases_rep, ``Isabelle.HOL.Native.Optional.cases_map,
    ``Isabelle.HOL.Native.Optional.cases_bind, ``Isabelle.HOL.Native.Optional.selector_some, ``Isabelle.HOL.Native.Optional.theOpt_rep,
    ``Maybe.nothing_eval, ``Maybe.just_eval, ``Maybe.case_eval, ``Maybe.installed_eval, ``Maybe.extra_witness,
    ``Maybe.Parsed.cases_eval, ``Maybe.Parsed.isNothing_eval, ``Maybe.Parsed.isJust_eval,
    ``Isabelle.HOL.Native.Optional.domainQuote, ``Isabelle.HOL.Native.Optional.domain_iff,
    ``Isabelle.HOL.Native.Optional.all_eq, ``Isabelle.HOL.Native.Optional.ex_eq,
    ``every_eq, ``someWhere_eq, ``Basic.comparator_iff,
    ``Variant.Regular.ofDeclared, ``Variant.Regular.simultaneous?,
    ``Variant.Regular.relabel_refl, ``Variant.Regular.relabel_trans,
    ``Variant.Regular.make, ``Variant.Regular.split, ``Variant.Regular.cases_hit, ``Variant.Regular.cases_curried,
    ``Variant.Regular.elim_iff, ``Variant.Regular.fold, ``Variant.Regular.nativeLeaves,
    ``Variant.Regular.operation, ``Variant.Regular.requested, ``Variant.Regular.sized,
    ``Variant.Regular.holds_iff, ``Variant.Regular.judgment_iff, ``Variant.Regular.linked_iff,
    ``Datatype.Indexed.Coordinates.representable_iff, ``Datatype.Indexed.Coordinates.fold_injective,
    ``Datatype.Indexed.Coordinates.canonical, ``Datatype.Indexed.Coordinates.cases_hit,
    ``Datatype.Indexed.Coordinates.cases_curried, ``Datatype.Indexed.Coordinates.model_eq_iff,
    ``Variant.Indexed.exports?, ``Variant.Indexed.representable_iff, ``Variant.Indexed.operation,
    ``Variant.Indexed.requested, ``Variant.Indexed.sized, ``Variant.selection_equation,
    ``Variant.Indexed.holds_iff, ``Variant.Indexed.view_judgment_iff, ``Variant.Indexed.linked_iff,
    ``Variant.Indexed.Example.linked, ``Variant.Indexed.Example.argument_eq, ``Variant.Indexed.Example.ground,
    ``Variant.Indexed.Example.equation, ``Variant.Indexed.Example.judgments, ``Variant.Indexed.Example.assertions,
    ``Datatype.Indexed.Ground.resolve, ``Datatype.Indexed.Ground.specialize, ``Datatype.Indexed.Ground.Fields.name,
    ``Datatype.Indexed.Ground.Checked.retains, ``Datatype.Indexed.Ground.bijective, ``Datatype.Indexed.Ground.member,
    ``Datatype.Indexed.Ground.back_make, ``Datatype.Indexed.Ground.split, ``Datatype.Indexed.Ground.test,
    ``Datatype.Indexed.Ground.select, ``Datatype.Indexed.Ground.model_eq,
    ``Variant.Ground.exports?, ``Variant.Ground.published, ``Variant.Ground.constructors, ``Variant.Ground.installed,
    ``Variant.Ground.reduct, ``Variant.Ground.judgment_iff, ``Variant.Ground.linked_iff,
    ``Variant.Ground.Example.exact_request, ``Variant.Ground.Example.generated, ``Variant.Ground.Example.linked,
    ``Variant.Ground.Example.exports, ``Variant.Ground.Example.same, ``Variant.Ground.Example.judgments,
    ``Variant.Ground.Example.open_rejected, ``Variant.Ground.Example.mismatch_rejected,
    ``Variant.Ground.Example.hit_holds, ``Variant.Ground.Example.equation, ``Variant.Ground.Example.read_returned,
    ``Datatype.Indexed.Ground.Client.Program.checked, ``Datatype.Indexed.Ground.Client.Program.lam,
    ``Datatype.Indexed.Ground.Client.Program.app, ``Datatype.Indexed.Ground.Client.Program.pair,
    ``Datatype.Indexed.Ground.Client.Program.fst, ``Datatype.Indexed.Ground.Client.Program.snd,
    ``Datatype.Indexed.Ground.Client.Program.cons, ``Datatype.Indexed.Ground.Client.Program.nil,
    ``Datatype.Indexed.Ground.Client.Program.branch, ``Datatype.Indexed.Ground.Client.Program.all,
    ``Datatype.Indexed.Ground.Client.Program.equal, ``Datatype.Indexed.Ground.Client.Program.holds_iff,
    ``Datatype.Indexed.Ground.Client.object_types,
    ``Datatype.Indexed.Ground.Client.field_eq, ``Datatype.Indexed.Ground.Client.routed_eq,
    ``Datatype.Indexed.Ground.Client.make, ``Datatype.Indexed.Ground.Client.test,
    ``Datatype.Indexed.Ground.Client.caseField, ``Datatype.Indexed.Ground.Client.make_eval,
    ``Datatype.Indexed.Ground.Client.tag_build, ``Datatype.Indexed.Ground.Client.case_eval,
    ``Standard.Variant.Indexed.Ground.original_key, ``Standard.Variant.Indexed.Ground.publication_key,
    ``Standard.Variant.Indexed.Ground.original_instance, ``Standard.Variant.Indexed.Ground.specialized_key,
    ``Standard.Variant.Indexed.Ground.named,
    ``Variant.Ground.client_iff, ``Variant.Ground.client_equation_iff,
    ``Variant.Ground.Example.miss_false,
    ``Variant.Ground.Example.Programs.read_bud, ``Variant.Ground.Example.Programs.read_back,
    ``Variant.Ground.Example.Programs.hit_true, ``Variant.Ground.Example.Programs.miss_false,
    ``Variant.Ground.Example.Programs.source_readback, ``Variant.Ground.Example.Programs.target_readback,
    ``Variant.Ground.Example.Programs.higherOrder, ``Variant.Ground.Example.Programs.claim_readback,
    ``Variant.Ground.Example.Programs.parsed_iff,
    ``Datatype.Indexed.Ground.Client.Names.plan_maps, ``Datatype.Indexed.Ground.Client.translate?,
    ``Datatype.Indexed.Ground.Client.Translation.checked, ``Datatype.Indexed.Ground.Client.Elaborates.program,
    ``Datatype.Indexed.Ground.Client.Generated.elaborates, ``Datatype.Indexed.Ground.Client.checkSaved?,
    ``Datatype.Indexed.Ground.Client.checkSaved?_generated, ``Datatype.Indexed.Ground.Client.Certificate.program,
    ``Datatype.Indexed.Ground.Client.Certificate.symbols, ``Datatype.Indexed.Ground.Client.Certificate.binding,
    ``Datatype.Indexed.Ground.Client.Binding.pair, ``Datatype.Indexed.Ground.Client.Binding.cons,
    ``Datatype.Indexed.Ground.Client.Binding.nil, ``Datatype.Indexed.Ground.Client.Binding.cond,
    ``Datatype.Indexed.Ground.Client.constructor_back, ``Datatype.Indexed.Ground.Client.ctor,
    ``Standard.Variant.Indexed.Ground.binding, ``Standard.Variant.Indexed.Ground.identifyAdapter?,
    ``Standard.Variant.Indexed.Ground.adapter_eq, ``Variant.Ground.saved_value, ``Variant.Ground.Example.Saved.linked,
    ``Variant.Ground.Example.Saved.accepted, ``Variant.Ground.Example.Saved.bud_generated,
    ``Variant.Ground.Example.Saved.plant_generated, ``Variant.Ground.Example.Saved.garden_distinct,
    ``Variant.Ground.Example.Saved.garden_false,
    ``Variant.Ground.Example.Saved.plant_eq, ``Variant.Ground.Example.Saved.wrong_channel,
    ``Variant.Ground.Example.Saved.wrong_type, ``Variant.Ground.Example.Saved.crossed_rejected,
    ``Variant.Ground.Example.Saved.reader_rejected, ``Variant.Ground.Example.Saved.unsupported,
    ``Datatype.Indexed.Ground.Client.checkSavedWith?_generated, ``Datatype.Indexed.Ground.Client.Guard.step?,
    ``Datatype.Indexed.Ground.Client.Guard.Rules.translate?, ``Datatype.Indexed.Ground.Client.Guard.Selector.payload,
    ``Datatype.Indexed.Ground.Client.Binding.tag, ``Datatype.Indexed.Ground.Client.Binding.fst,
    ``Datatype.Indexed.Ground.Client.Binding.snd, ``Datatype.Indexed.Ground.Client.SavedInstance.eval_body,
    ``Datatype.Indexed.Ground.Client.checkInstance?, ``Datatype.Indexed.Ground.Client.InstanceCertificate.program,
    ``Datatype.Indexed.Ground.Client.InstanceCertificate.symbols, ``Datatype.Indexed.Ground.Client.InstanceCertificate.binding,
    ``Standard.Variant.Indexed.Ground.tagBinding, ``Standard.Variant.Indexed.Ground.payloadBinding,
    ``Variant.Ground.client_value, ``Variant.Ground.claim_run_iff,
    ``Variant.Ground.Example.Saved.reader_accepted, ``Variant.Ground.Example.Saved.read_generated,
    ``Variant.Ground.Example.Saved.read_eq, ``Variant.Ground.Example.Saved.claim_generated,
    ``Variant.Ground.Example.Saved.claim_iff, ``Variant.Ground.Example.Saved.assertions,
    ``Variant.Ground.Example.Saved.missing_guard, ``Variant.Ground.Example.Saved.probe_typed,
    ``Variant.Ground.Example.Saved.exact_guard,
    ``Variant.Ground.Example.Sprout.linked, ``Variant.Ground.Example.Sprout.accepted,
    ``Variant.Ground.Example.Sprout.rejected, ``Variant.Ground.Example.Sprout.got_generated,
    ``Variant.Ground.Example.Sprout.got_iff, ``Variant.Ground.Example.Sprout.got_true,
    ``Variant.Ground.Example.Sprout.got,
    ``Datatype.Indexed.Coordinates.fold_injective_of, ``Datatype.Indexed.Coordinates.probe_fold,
    ``Datatype.Indexed.Coordinates.image_preserves, ``Datatype.Indexed.Coordinates.image_read,
    ``Datatype.Indexed.Coordinates.forall_image, ``Datatype.Indexed.Coordinates.exists_image,
    ``Datatype.Indexed.Coordinates.unrestricted_iff, ``Variant.Indexed.image_judgment_iff,
    ``Variant.Indexed.Uniform.Layer.guarded_map, ``Variant.Indexed.Uniform.client_text,
    ``Variant.Indexed.Uniform.declarations, ``Variant.Indexed.Uniform.linked, ``Variant.Indexed.Uniform.nominal,
    ``Variant.Indexed.Uniform.Source.at_width, ``Variant.Indexed.Uniform.Source.child_width,
    ``Variant.Indexed.Uniform.Source.child_type, ``Variant.Indexed.Uniform.Source.returns_fixed,
    ``Variant.Indexed.Uniform.knotMap, ``Variant.Indexed.Uniform.vineMap, ``Variant.Indexed.Uniform.guard_eq,
    ``Variant.Indexed.Uniform.match_eq, ``Variant.Indexed.Uniform.tagged_injective,
    ``Variant.Indexed.Uniform.tagged_image, ``Variant.Indexed.Uniform.tagged_not_onto,
    ``Variant.Indexed.Uniform.realize, ``Variant.Indexed.Uniform.realize_grow, ``Variant.Indexed.Uniform.realize_fetch,
    ``Variant.Indexed.Uniform.grow_eq, ``Variant.Indexed.Uniform.fetch_eq, ``Variant.Indexed.Uniform.forall_fetch,
    ``Variant.Indexed.Uniform.fetch_leaf, ``Variant.Indexed.Uniform.fetch_back, ``Variant.Indexed.Uniform.equations,
    ``Variant.exports?, ``Variant.Exported.atSymbol, ``Variant.slot_iff,
    ``Basic.Order.coordinates, ``Basic.Order.installed, ``Basic.Order.encoded, ``Basic.Order.elim_iff, ``Basic.Order.cases_eq,
    ``Maybe.embed_eq, ``Maybe.constructors_iff, ``Maybe.elim_iff, ``Maybe.match_eq, ``Maybe.encoded_none, ``Maybe.encoded_some,
    ``Maybe.Parsed.repr_eq, ``Maybe.Parsed.case_option, ``Maybe.Parsed.map_option, ``Maybe.Parsed.bind, ``Maybe.Parsed.equality_iff,
    ``Maps.table_injective, ``Maps.lookup_eval, ``Maps.union_eval]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.ToIsabelle
