module

public import Silmaril.Formats.Rasl.Host.Defs
import Silmaril.Proofs.Formats.Rasl.Chars
import Silmaril.Proofs.Formats.Rasl.Host

/-! Valid hosts are printable ASCII, and AT Protocol handles are valid hosts unless a label has
`-` in its third and fourth positions. -/

@[expose] public section

namespace Silmaril.Formats.Rasl.Host

/-- A valid host has only letters, digits, `-`, `.`, `[`, `]` and `:`. -/
theorem isHintChar_of_valid {text : List Char} (h : verdict text = .valid) :
    ∀ c ∈ text, isHintChar c = true := Proofs.Formats.Rasl.hintChar_of_valid h

/-- **A handle is a hint** when no label has `-` in its third and fourth positions
(`Atproto.Handle.valid`). Without that condition the claim is false: `ab--cd.bsky.social` is a
valid handle, and `CheckHyphens` makes it an invalid host (`Conformance`). -/
theorem verdict_handle {text : List Char} (handle : Formats.Atproto.Handle.valid text = true)
    (hyphens : ∀ l ∈ text.splitOn '.', hyphens34 l = false) : verdict text = .valid :=
  Proofs.Formats.Rasl.Host.verdict_handle handle hyphens

end Silmaril.Formats.Rasl.Host
