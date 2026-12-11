module

public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Thms

/-! # Reuse independent batches of already checked observations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback.Provenance
open Core Standard.VerifiedTargets.Emitted
variable {F : Fragment} {t ss} {d : Standard.Linked t ss} {T : ClaimTable d.development.world F}

/-- This projection is only used on complete consumer rows. The
expression checker separately requires the original selected header. -/
def occurrences (I : ImportsTable F) (xs : Fields) : Uses :=
  ((read I (xs.take 4) .bool xs).map (fun v => (ToHOL.refs v).map I.key)).getD []

theorem Consumer.occurs (c : Consumer T) :
    occurrences T.names c.fields = (c.refs T).map T.names.key := by
  have h := c.read.checked.decoded
  rw [Subject.decode, c.read.checked.fields.1, Option.bind_some] at h
  rw [occurrences, h]; rfl

theorem uses_fields (cs : List (Consumer T)) :
    uses T cs = (cs.map Consumer.fields).flatMap (occurrences T.names) := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    simpa only [uses, List.map_cons, List.flatMap_cons, List.map_append, Consumer.occurs] using
      congrArg ((a.refs T).map T.names.key ++ ·) ih

end Silmaril.Logic.Lem.Directives.Readback.Provenance
