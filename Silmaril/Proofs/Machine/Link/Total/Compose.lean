module

public import Silmaril.Machine.Link.Total.Defs
public import Silmaril.Machine.Link.Contract.Thms

@[expose] public section
namespace Silmaril.Machine.Link.Total.Proofs

open Silmaril.Formats.ELF (Header)
open Silmaril.Formats.ELF.Link (Relocator)
open Contract (Image Extends)
open Silmaril.Machine.Link.Unit (TU Entry)

universe u
variable {Tag : Type} {Spec : Type u} [DecidableEq Tag]
  {accepts : Header → Bool} {relocate : Relocator} {policy : Abi.Policy Tag}
  {units : List (TU Tag Spec)} {L : Logic Spec} {ctx : Image}

theorem compose (link : Linked accepts relocate policy units) (sectionLocal : Unit.SectionLocal relocate)
    {rank : Nat → Nat} {external : List (Entry Tag Spec)}
    (context : Extends link.image ctx) (bodies : link.Local L ctx)
    (imports : link.Imports L rank external) (externals : link.Externals L ctx external) :
    link.Exports L ctx := by
  obtain ⟨abi, _, linked⟩ := Abi.linkAbi_some link.linked
  have images := (Unit.linkUnits_eq_units sectionLocal link.linked).2
  have exportAddress {slot : Nat} {unit : TU Tag Spec} {e : Entry Tag Spec}
      (owner : units[slot]? = some unit) (exported : e ∈ unit.exports) :
      link.address e.name = unit.exportAddr (Unit.restrict link.layout slot) e.name :=
    Contract.globalValuation_export linked (slot := slot) (by simp [owner])
      (Contract.exports_defined abi owner exported)
  have byRank : ∀ n slot unit, rank slot = n → units[slot]? = some unit →
      ∀ e ∈ unit.exports, ∀ a, link.address e.name = some a → L.Returns a e.spec ctx := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n lower =>
      intro slot unit ranked owner e exported a address
      have object : (units.map TU.object)[slot]? = some unit.object := by simp [owner]
      refine bodies slot unit owner (Contract.restrict_wellPlaced linked object) (images slot unit owner)
        ((Contract.Extends.of_subset fun _ h => (List.mem_filter.mp h).1).trans context) ?_ e exported a ((exportAddress owner exported).symm.trans address)
      · intro i imported target actual
        obtain ⟨resolved, found, supply⟩ := imports slot unit owner i imported
        have eq : resolved = target := Option.some.inj (found.symm.trans actual)
        subst resolved
        rcases supply with ⟨providerSlot, provider, installed, smaller, offer, offered, name, sub⟩ |
          ⟨ext, listed, name, _, _, sub⟩
        · exact L.sub sub
            (lower _ (ranked ▸ smaller) _ _ rfl installed offer offered target (name ▸ actual))
        · exact L.sub sub (externals ext listed target (name ▸ actual))
  exact fun slot unit owner => byRank (rank slot) slot unit rfl owner

end Silmaril.Machine.Link.Total.Proofs
