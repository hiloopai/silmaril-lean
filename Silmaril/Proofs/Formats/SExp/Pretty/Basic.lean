module

public import Silmaril.Formats.SExp.Pretty.Defs
public import Silmaril.Formats.Wadler.Thms

/-!
# Proofs for the S-expression printing policies

The measurement and rendering laws stated in `Silmaril.Formats.SExp.Pretty.Thms`.
A document built only from `nil`/`text`/`cat`/`nest` (no `line`, no `group`)
renders flat with exact column accounting (`render_noBreak`); the `compact`
policy is such a document, and the flattened forms of both policies equal the
audited `SExpPrinter.printSExp2With`.
-/

@[expose] public section

universe u

namespace Silmaril.Proofs.Formats.SExp.Pretty

open Silmaril.Formats
open Silmaril.Formats.Wadler (Doc)
open Silmaril.Formats.SExpPretty

variable {α : Type u}

/-- A document with no `line` and no `group`: it has a single layout. -/
def NoBreak : Doc → Prop
  | .nil => True
  | .text _ => True
  | .line => False
  | .cat x y => NoBreak x ∧ NoBreak y
  | .nest _ x => NoBreak x
  | .group _ => False

/-- A break-free document renders as its flat form, advancing the column by its
flat width, at every width, indentation and starting column. -/
theorem render_noBreak : ∀ {d : Doc}, NoBreak d → ∀ w i k,
    Doc.render w i k d = (Doc.flat d, k + Doc.flatW d)
  | .nil, _, _, _, _ => by simp [Doc.render, Doc.flat, Doc.flatW]
  | .text s, _, _, _, _ => by simp [Doc.render, Doc.flat, Doc.flatW]
  | .line, h, _, _, _ => by simp only [NoBreak] at h
  | .cat x y, h, w, i, k => by
      simp only [NoBreak] at h
      simp only [Doc.render, Doc.flat, Doc.flatW]
      rw [render_noBreak h.1 w i k, render_noBreak h.2 w i (k + Doc.flatW x)]
      simp [Nat.add_assoc]
  | .nest j x, h, w, i, k => by
      simp only [NoBreak] at h
      simp only [Doc.render, Doc.flat, Doc.flatW]
      exact render_noBreak h w (i + j) k
  | .group x, h, _, _, _ => by simp only [NoBreak] at h

/-! ## Flattened forms equal the audited printer -/

/-- Both policies' flat forms equal `SExpPrinter.printSExp2With`, proved
together with the tail versions. -/
theorem flat_compact_and_tail (printAtom : α → String) (e : SExp2 α) :
    Doc.flat (compact printAtom e) = SExpPrinter.printSExp2With printAtom e ∧
    Doc.flat (compactTail printAtom e) = SExpPrinter.printTailWith printAtom e := by
  induction e with
  | nil => simp [compact, compactTail, SExpPrinter.printSExp2With, SExpPrinter.printTailWith, Doc.flat]
  | atom v => simp [compact, compactTail, SExpPrinter.printSExp2With, SExpPrinter.printTailWith, Doc.flat]
  | cons car cdr ihcar ihcdr =>
      refine ⟨?_, ?_⟩
      · simp only [compact, SExpPrinter.printSExp2With, Doc.flat, ihcar.1, ihcdr.2,
          String.append_assoc]
      · simp only [compactTail, SExpPrinter.printTailWith, Doc.flat, ihcar.1, ihcdr.2,
          String.append_assoc]

theorem flat_grouped_and_tail (printAtom : α → String) (e : SExp2 α) :
    Doc.flat (grouped printAtom e) = SExpPrinter.printSExp2With printAtom e ∧
    Doc.flat (groupedTail printAtom e) = SExpPrinter.printTailWith printAtom e := by
  induction e with
  | nil => simp [grouped, groupedTail, SExpPrinter.printSExp2With, SExpPrinter.printTailWith, Doc.flat]
  | atom v => simp [grouped, groupedTail, SExpPrinter.printSExp2With, SExpPrinter.printTailWith, Doc.flat]
  | cons car cdr ihcar ihcdr =>
      refine ⟨?_, ?_⟩
      · simp only [grouped, SExpPrinter.printSExp2With, Doc.flat, ihcar.1, ihcdr.2,
          String.append_assoc]
      · simp only [groupedTail, SExpPrinter.printTailWith, Doc.flat, ihcar.1, ihcdr.2,
          String.append_assoc]

/-! ## `compact` is break-free -/

theorem noBreak_compact (printAtom : α → String) (e : SExp2 α) :
    NoBreak (compact printAtom e) ∧ NoBreak (compactTail printAtom e) := by
  induction e with
  | nil => refine ⟨?_, ?_⟩ <;> simp [NoBreak, compact, compactTail]
  | atom v => refine ⟨?_, ?_⟩ <;> simp [NoBreak, compact, compactTail]
  | cons car cdr ihcar ihcdr =>
      refine ⟨?_, ?_⟩
      · simp only [compact, NoBreak, true_and, and_true]
        exact ⟨ihcar.1, ihcdr.2⟩
      · simp only [compactTail, NoBreak, true_and]
        exact ⟨ihcar.1, ihcdr.2⟩

/-! ## Rendering laws -/

/-- `compact` renders to the audited printer string at every width. -/
theorem pretty_compact (printAtom : α → String) (e : SExp2 α) (w : Nat) :
    Doc.pretty w (compact printAtom e) = SExpPrinter.printSExp2With printAtom e := by
  simp only [Doc.pretty, render_noBreak (noBreak_compact printAtom e).1 w 0 0]
  exact (flat_compact_and_tail printAtom e).1

/-- A `grouped` document whose flat width fits the page is rendered flat. -/
theorem pretty_grouped_flat (printAtom : α → String) (e : SExp2 α) (w : Nat)
    (h : Doc.flatW (grouped printAtom e) ≤ w) :
    Doc.pretty w (grouped printAtom e) = Doc.flat (grouped printAtom e) := by
  cases e with
  | nil => simp [Doc.pretty, grouped, Doc.render, Doc.flat]
  | atom v => simp [Doc.pretty, grouped, Doc.render, Doc.flat]
  | cons car cdr =>
      simp only [grouped] at h ⊢
      exact Doc.pretty_group_flat h

end Silmaril.Proofs.Formats.SExp.Pretty
