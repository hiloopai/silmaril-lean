module

/-! The `HAVE`, `CASE` and `SUFFICES` fixtures share the edit that replaces `Gap`'s proof.
Keep its original name without requiring any of the example proofs. -/

namespace Silmaril.ProofFormats.TLA.Integer.Suffices.Examples

meta section

/-- Replace `Gap`'s leaf proof with `proof`, then apply `edits`. -/
public def withProof (proof : String) (edits : List (String × String)) :
    List (String × String) :=
  ("BY ONLY Gap!Lower, Gap!Upper, Width, Small", proof) :: edits

end

end Silmaril.ProofFormats.TLA.Integer.Suffices.Examples
