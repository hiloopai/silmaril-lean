module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Mly.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Mly

/-! # Source productions used by an arbitrary file certificate -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser.Certificate

/-- Every number used in a successful reconstruction is in the allowed
range and has a reduction on a bounded subinterval of the original input. -/
theorem file_rule {ts w ds n} (hr : reconstruct ts w = some ds) (hu : w.Uses n) :
    FileRule n ∧ ∃ p, rule? grammar n = some p ∧ Reduction ts n p :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.file_rule hr hu

/-- The numbered rule and its action text occur together in the checked
document. The reduction executes the Surface interpretation. -/
theorem Mly.Records.used {d text ts w ds n} (h : Mly.Records d text)
    (hr : reconstruct ts w = some ds) (hu : w.Uses n) :
    FileRule n ∧ ∃ p body, d.rows[n-1]? = some (p, body) ∧ Reduction ts n p :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.recorded h hr hu

/-- The original tree, production numbers and all local reduction evidence
refer to the same scanned input. -/
theorem Mly.Records.checked {d text w f} (h : Mly.Records d text) (hf : check w f = true) :
    ∃ ts : Array Lexer.Token, Lexer.ScanSyntax {file := f.filename} .adjacent f.source.toList (.ok ts.toList) ∧
      Builds (d.rows.map Prod.fst).toArray ts ["file"] 0 [.decls f.decls] ts.size ∧
      ∀ n, w.Uses n → FileRule n ∧ ∃ p body, d.rows[n-1]? = some (p, body) ∧ Reduction ts n p :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.checked h hf

/-- Specialize ordinary selection to the source rows of a verified grammar partition. -/
theorem Mly.Records.selected_iff {d text filename source f} (h : Mly.Records d text) :
    parseFileNamed filename source = .ok f ↔ Selected (d.rows.map Prod.fst).toArray (filename,source) f := by
  rw [h.numbered, parseFileNamed_selected_iff]

/-- Every ordinary success admits a witness with reductions justified
by the source rows on bounded intervals of the original tokens. -/
theorem Mly.Records.parsed {d text filename source f} (h : Mly.Records d text)
    (hp : parseFileNamed filename source = .ok f) :
    ∃ w, parse filename source w = some f ∧ ∃ ts : Array Lexer.Token,
      Lexer.ScanSyntax {file := f.filename} .adjacent f.source.toList (.ok ts.toList) ∧
      Builds (d.rows.map Prod.fst).toArray ts ["file"] 0 [.decls f.decls] ts.size ∧
      ∀ n, w.Uses n → FileRule n ∧ ∃ p body, d.rows[n-1]? = some (p, body) ∧ Reduction ts n p := by
  obtain ⟨w,hw⟩ := parse_certificate_iff.mpr hp
  exact ⟨w,hw,h.checked (parse_iff.mp hw).2⟩

end Silmaril.Logic.Lem.Surface.Parser.Certificate
