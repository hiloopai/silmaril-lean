module

public import Silmaril.Cerberus.Link.Defs
public import Silmaril.Semantics.Footprint.Thms
public import Silmaril.Semantics.Linking.Relational.Thms
import Silmaril.Proofs.Cerberus.Link.Basic

@[expose] public section
namespace Silmaril.Cerberus.Link

open Silmaril.Semantics
open Silmaril.Semantics.Linking.Relational

theorem link_iff {left right out : View} :
    ((left, right), out) ∈ link ↔ Strong left right ∧ out = left.merge right := by
  rw [link, ofWitnesses_iff]
  exact ⟨fun ⟨w, _, eq⟩ => ⟨w.strong, eq⟩, fun ⟨h, eq⟩ => ⟨⟨h⟩, Set.mem_univ _, eq⟩⟩

theorem linkUnits_iff {left right : TranslationUnit} {out : View} :
    ((left, right), out) ∈ linkUnits ↔
      Strong left.view right.view ∧ out = left.view.merge right.view :=
  link_iff

theorem check_isSome_iff {left right : View} :
    (check left right).isSome ↔ ∃ out, ((left, right), out) ∈ link := by
  by_cases h : Strong left right <;> simp [check, h, link_iff]

/-- Every discharged obligation has a definition and a generic typed resolution receipt. -/
theorem Witness.resolves {left right : View} (w : Witness left right)
    {req : Obligation} (required : req ∈ (left.merge right).requirements) :
    ∃ offered ∈ (left.merge right).definitions,
      Footprint.Resolution policy .staticLink req.unit offered.unit
        (keys (left.merge right)) (keys (left.merge right)) req.key ⟨req, offered⟩ :=
  Proofs.resolves w required

end Silmaril.Cerberus.Link
