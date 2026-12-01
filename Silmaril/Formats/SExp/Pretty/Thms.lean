module

public import Silmaril.Formats.SExp.Pretty.Defs
public import Silmaril.Formats.Wadler.Thms
import Silmaril.Proofs.Formats.SExp.Pretty.Basic

/-!
# Laws for the S-expression printing policies

* **Flattened form.** Both `compact` and `grouped` flatten to the audited general
  printer `SExpPrinter.printSExp2With`:
  `flat_compact`, `flat_grouped`, and hence `flat_grouped_eq_compact` and the
  width law `flatW_grouped`.
* **Compact rendering is width-independent**: `pretty_compact`, and the `String`
  specialization `renderCompact_eq : renderCompact w e = SExpPrinter.printSExp2 e`.
* **Grouped, when it fits, equals the compact one-liner**: `pretty_grouped_fit`.
* **Roundtrip (inherited, scoped).** Where the checked printer `printSExp2?`
  succeeds, the compact render parses back to the original: `parse_renderCompact`.
  No roundtrip is claimed for the broken multi-line grouped output.

See `Silmaril.Formats.SExp.Pretty.Defs` for the policies and the validity scope,
and `Silmaril.Formats.Wadler.Defs` for the renderer's documented deviations.
-/

@[expose] public section

universe u

namespace Silmaril.Formats.SExpPretty

open Silmaril.Formats
open Silmaril.Formats.Wadler (Doc)

variable {α : Type u}

/-! ## Flattened forms -/

/-- The compact policy flattens to the audited general printer. -/
theorem flat_compact (printAtom : α → String) (e : SExp2 α) :
    Doc.flat (compact printAtom e) = SExpPrinter.printSExp2With printAtom e :=
  (Silmaril.Proofs.Formats.SExp.Pretty.flat_compact_and_tail printAtom e).1

/-- The grouped policy flattens to the audited general printer. -/
theorem flat_grouped (printAtom : α → String) (e : SExp2 α) :
    Doc.flat (grouped printAtom e) = SExpPrinter.printSExp2With printAtom e :=
  (Silmaril.Proofs.Formats.SExp.Pretty.flat_grouped_and_tail printAtom e).1

/-- The two policies share a flattened form: `grouped` only adds layout choices. -/
theorem flat_grouped_eq_compact (printAtom : α → String) (e : SExp2 α) :
    Doc.flat (grouped printAtom e) = Doc.flat (compact printAtom e) := by
  rw [flat_grouped, flat_compact]

/-- The flat width of a `grouped` document is the length of the one-line print. -/
theorem flatW_grouped (printAtom : α → String) (e : SExp2 α) :
    Doc.flatW (grouped printAtom e) = (SExpPrinter.printSExp2With printAtom e).length := by
  rw [← Doc.flatW_eq_length, flat_grouped]

/-! ## Rendering -/

/-- `compact` renders to the one-line print at every width. -/
theorem pretty_compact (printAtom : α → String) (e : SExp2 α) (w : Nat) :
    Doc.pretty w (compact printAtom e) = SExpPrinter.printSExp2With printAtom e :=
  Silmaril.Proofs.Formats.SExp.Pretty.pretty_compact printAtom e w

/-- `renderCompact` is exactly the existing general printer `printSExp2`, at any width. -/
theorem renderCompact_eq (w : Nat) (e : SExp2 String) :
    renderCompact w e = SExpPrinter.printSExp2 e :=
  Silmaril.Proofs.Formats.SExp.Pretty.pretty_compact SExpPrinter.quote e w

/-- A `grouped` document whose one-line width fits the page renders byte-for-byte
as the compact one-liner. -/
theorem pretty_grouped_fit (printAtom : α → String) (e : SExp2 α) {w : Nat}
    (h : Doc.flatW (grouped printAtom e) ≤ w) :
    Doc.pretty w (grouped printAtom e) = SExpPrinter.printSExp2With printAtom e := by
  rw [Silmaril.Proofs.Formats.SExp.Pretty.pretty_grouped_flat printAtom e w h, flat_grouped]

/-- `renderGrouped` agrees with `printSExp2` whenever the whole expression fits. -/
theorem renderGrouped_fit (e : SExp2 String) {w : Nat}
    (h : (SExpPrinter.printSExp2 e).length ≤ w) :
    renderGrouped w e = SExpPrinter.printSExp2 e := by
  have h' : Doc.flatW (grouped SExpPrinter.quote e) ≤ w := by
    rw [flatW_grouped]; exact h
  simpa only [renderGrouped, groupedS, SExpPrinter.printSExp2] using
    pretty_grouped_fit SExpPrinter.quote e h'

/-! ## Roundtrip, scoped to the checked printer -/

/-- Where the checked printer `printSExp2?` succeeds, parsing the compact render
recovers the original expression — at every width. No claim is made about the
broken multi-line grouped output. -/
theorem parse_renderCompact {e : SExp2 String} {t : String} (w : Nat)
    (h : SExpPrinter.printSExp2? e = some t) :
    SExpParser.parseSExp2? (renderCompact w e) = some e := by
  rw [renderCompact_eq]
  simp only [SExpPrinter.printSExp2?] at h
  split at h
  · next hc => exact hc
  · next => exact absurd h (by simp)

end Silmaril.Formats.SExpPretty
