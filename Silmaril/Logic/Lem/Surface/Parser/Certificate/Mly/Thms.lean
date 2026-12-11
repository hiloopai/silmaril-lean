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

end Silmaril.Logic.Lem.Surface.Parser.Certificate
