module

public meta import Silmaril.ProofFormats.TLA.Integer.ProofEdits

/-! Source edits shared by the named `HAVE` proofs and the uncited continuation. -/

namespace Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples

open Integer.Suffices.Examples (withProof)

meta section

/-- The proof of `Gap` with a named `HAVE` in the proof of `<1>1`. -/
public def namedProof : String :=
  "<1>1. x < y => flag\n  <2>h. HAVE x + 1 <= y\n" ++
  "  <2> QED BY ONLY <2>h, Gap!Upper, Width, Small\n<1> QED BY ONLY <1>1, Gap!Lower"

/-- Replace `Gap`'s leaf proof with `namedProof`, then apply `edits`. -/
public def withNamed (edits : List (String × String)) : List (String × String) :=
  withProof namedProof edits

/-- The discriminating `HAVE`. -/
public def withExact (edits : List (String × String)) : List (String × String) :=
  withNamed (("HAVE x + 1 <= y", "HAVE x + 1 <= y /\\ ~flag") :: edits)

end

end Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples
