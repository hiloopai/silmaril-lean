module

public import Consumers
meta import Lean.Util.CollectAxioms

/-! # One Isabelle/HOL signature per batch of native equations and consumers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open NativeFields Core Lem.ToHOL
attribute [local irreducible] Shallow.MaybeClaims.Whole.linked
noncomputable section

universe u
variable {xs : Fields}

abbrev bools := Boolean.reader client
abbrev boolTypes := bools.names.batchDomains [] booleans

theorem bool_sat (hit : xs ∈ booleans)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (bools.names.layout boolTypes).sign).Mod)
    (logic : Representation (bools.names.binding boolTypes) bools.model Fin.elim0 N.obj.as.object) :
    let c := (boolClaim hit).2
    Isabelle.Pure.Valid N.obj.as (bools.names.sentence boolTypes c.checked.term (c.domains hit)
      ((Subject.claim _).uses c.checked.decoded)) :=
  (bools.names.sentence_iff _ _ N logic _ _ _).mpr ((bools.value _ (boolClaim hit).2).trans (holds _))

abbrev orders := Order.reader client orderInputs
abbrev orderTypes := orders.names.batchDomains Order.nativeRows ordering

theorem order_sat (hit : xs ∈ ordering)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (orders.names.layout orderTypes).sign).Mod)
    (E : AtomEquiv world.types (orders.names.layout orderTypes) Fin.elim0 N.obj.as.object)
    (base : ∀ r ∈ Order.base, (Instances.ofSlots (orders.names.binding orderTypes) E).agrees orders.model r)
    (laws : ∀ p ∈ orders.names.premises orderTypes (Order.nativeSpec orderInputs.view) (List.subset_append_left ..),
      Isabelle.Pure.Valid N.obj.as p) :
    let c := (orderClaim hit).2
    Isabelle.Pure.Valid N.obj.as (orders.names.sentence orderTypes c.checked.term (c.domains hit)
      ((Subject.claim _).uses c.checked.decoded)) :=
  (orders.isabelle_branches_iff _ (orderClaim hit).2 N E (Order.nativeSpec orderInputs.view)
    (List.subset_append_left ..) _ base laws).mpr (holds _)

abbrev opts := Options.reader client optionInputs
abbrev optionTypes := opts.names.batchDomains Options.nativeRows options

theorem option_sat (hit : xs ∈ options)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (opts.names.layout optionTypes).sign).Mod)
    (E : AtomEquiv world.types (opts.names.layout optionTypes) Fin.elim0 N.obj.as.object)
    (base : ∀ r ∈ Options.initial, (Instances.ofSlots (opts.names.binding optionTypes) E).agrees opts.model r)
    (laws : ∀ p ∈ opts.names.premises optionTypes (Options.nativeSpec optionInputs.view) (List.subset_append_left ..),
      Isabelle.Pure.Valid N.obj.as p) :
    let c := (optionClaim hit).2
    Isabelle.Pure.Valid N.obj.as (opts.names.sentence optionTypes c.checked.term (c.domains hit)
      ((Subject.claim _).uses c.checked.decoded)) :=
  (opts.isabelle_branches_iff _ (optionClaim hit).2 N E (Options.nativeSpec optionInputs.view)
    (List.subset_append_left ..) _ base laws).mpr (holds _)

run_elab do
  for thm in [``bool_sat, ``order_sat, ``option_sat] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
