module

public import Silmaril.Logic.Lem.Surface.Syntax.Defs
import Silmaril.Logic.Lem.Surface.Parser.Declarations

/-! # Parsing Lem source files -/

public section
namespace Silmaril.Logic.Lem.Surface

/-- Parse the entire source, preserving its original text for diagnostics and tooling.
The filename supplies source locations. No dependency is loaded or name resolved. -/
def parseFileNamed (filename source : String) : Except Diagnostic File := do
  let tokens ← Lexer.tokenize filename source
  let (ds,_) ← Parser.file.run { tokens }
  return ⟨filename,source,ds⟩

/-- Parse an anonymous source file. -/
def parseFile (source : String) : Except Diagnostic File :=
  parseFileNamed "<input>" source

end Silmaril.Logic.Lem.Surface
