module

public import Silmaril.Formats.Email.IMF.FieldValues.Identification
public import Silmaril.Formats.Email.IMF.FieldValues.Trace
public import Silmaril.Formats.Email.IMF.FieldValues.Unstructured

/-! # Complete-body and source-span adapters for IMF field values -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.FieldValues

/-- Recognition on a half-open interval of the original message. The bounds
prevent list slicing from silently accepting a truncated or reversed span. -/
def Production.ReadsAt {W V : Type} (g : Production W V) (L : Lexicon) (p : Profile)
    (source : Octets) (start stop : Nat) (v : V) : Prop :=
  start ≤ stop ∧ stop ≤ source.length ∧ g.Reads L p ((source.drop start).take (stop - start)) v

end Silmaril.Formats.Email.IMF.FieldValues
