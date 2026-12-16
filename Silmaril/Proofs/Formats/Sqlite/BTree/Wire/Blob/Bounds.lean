module

public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Thms

public section
namespace Silmaril.Proofs.SqlitePage
open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree.Wire
variable {f : Integrity.Ownership.Frame} {n : Nat} (p : Local.Page f n)

theorem header : Integrity.headerOffset n + p.view.kind.headerSize ≤ p.view.page.length := by
  have e := p.reads.coherent
  simp only [PageView.coherentOk, Bool.and_eq_true, Header.coherentOk, Span.boundedOk,
    decide_eq_true_eq] at e
  have hh := e.1.1.1.1.1.1.1.1.2
  rw [p.reads.framed.number] at hh
  have := p.reads.framed.fits
  have := p.reads.framed.usable
  change Integrity.headerOffset n + p.view.header.kind.headerSize + 2 * p.view.header.cellCount ≤ _ at hh
  unfold PageView.kind
  omega

theorem cell (c : CellView) (mem : c ∈ p.view.cells) :
    c.span.start + c.span.length ≤ p.view.page.length := by
  have e := p.reads.coherent
  simp only [PageView.coherentOk, Bool.and_eq_true, List.all_eq_true] at e
  have hc := (e.1.1.2 c mem).2
  simp only [CellView.coherentOk, Bool.and_eq_true, Span.boundedOk, decide_eq_true_eq] at hc
  have := p.reads.framed.fits
  have := p.reads.framed.usable
  unfold Span.length
  omega

end Silmaril.Proofs.SqlitePage
