module

public import Silmaril.Logic.Lem.Development.Source.Defs

/-! # Which imports can reach a given class of final interpretations? -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core
open Elaboration (World Extension)
open Institution.Admission (Predicate)

/-- Work backward through the checked history. Substitute the unique
implementation at a definition. At a primitive batch, the *same*
fresh table must meet the installation contract and the requirements
of the remaining history. Check the initial contract separately. -/
def canExtend (P : InstallPolicy) {u v : World} (e : Extension u v)
    (Q : Predicate (Interpretation v.frag)) : Predicate (Interpretation u.frag) :=
  match e with
  | .id .. | .note .. | .replace .. => Q
  | .add _ _ _ t .. => Directives.Inline.extend (Elaboration.define t) ⁻¹' Q
  | .install _ p _ => {M | ∃ a, join M a ∈ (P p).admitted ∧ join M a ∈ Q}
  | .comp a b => canExtend P a (canExtend P b Q)

/-- Retain the old presentation, restricting its imports to the
interpretations that can finish this history. -/
def reachable (P : InstallPolicy) {u v : World} (e : Extension u v) (C : Contract u.frag) :
    Contract u.frag :=
  ⟨C.imports ∩ canExtend P e Set.univ, C.laws⟩

/-- A specification for *independent* batches. Keep the prepared
carriers and the fresh references while allowing the preceding tables
to vary. For a dependent source rule its meaning at a changed old
interpretation requires separate validation. -/
def freshReference : InstallPolicy := fun {w} p =>
  primitives fun M a => ∃ h : w.types = M.types, h ▸ p.reference = a

end Silmaril.Logic.Lem.Development
