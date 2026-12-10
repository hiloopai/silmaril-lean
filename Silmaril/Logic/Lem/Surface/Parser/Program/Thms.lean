module

public import Silmaril.Logic.Lem.Surface.Parser.Program.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Modules.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Relations.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Directives.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Values
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Program
import Silmaril.Proofs.Logic.Lem.Surface.Parser.ProgramComplete

/-! # Source and AST equivalence for mixed Lem files -/

public section
namespace Silmaril.Logic.Lem.Surface
open Lexer

namespace Parser

variable {ts : Array Token} {i j : Nat} {u : Cursor}

theorem ValueSyntax.covers {v} (h : ValueSyntax ts i v j) : ∃ s, Covers ts i j s :=
  Proofs.Logic.Lem.Surface.Parser.value_covers h

theorem ProgramItem.range {d} (h : ProgramItem ts i d j) : ∃ k, DeclRange ts i k j d.span :=
  Proofs.Logic.Lem.Surface.Parser.program_range h

theorem Series.program {ds} (hs : Series Eq (ModuleItem ts) i ds j) : Series Eq (ProgramItem ts) i ds j :=
  Proofs.Logic.Lem.Surface.Parser.series_program hs

theorem Series.program_member {ds d} (h : Series Eq (ProgramItem ts) i ds j) (hm : d ∈ ds) :
    ∃ a b, i ≤ a ∧ b ≤ j ∧ ProgramItem ts a d b :=
  Proofs.Logic.Lem.Surface.Parser.program_member h hm

theorem Series.program_ordered {source : String} {ds} (h : Series Eq (ProgramItem ts) i ds j)
    (hs : Lexer.Stream 0 source.toList ts.toList) :
    ds.Pairwise (fun d e => d.span.stop.offset ≤ e.span.start.offset) :=
  Proofs.Logic.Lem.Surface.Parser.program_ordered hs h

theorem file_sound {source : String} {ds} (hs : Lexer.Stream 0 source.toList ts.toList)
    (h : file.run ⟨ts,i⟩ = .ok (ds,u)) :
    u = ⟨ts,ts.size-1⟩ ∧ ds ≠ [] ∧ Series Eq (ProgramItem ts) i ds (ts.size-1) :=
  Proofs.Logic.Lem.Surface.Parser.program_sound hs h

/-- Compatibility with the earlier directive-free fragment. -/
theorem file_program {source : String} {ds} (hs : Lexer.Stream 0 source.toList ts.toList)
    (hf : ∀ d ∈ ds, ProgramDecl d.val) (h : file.run ⟨ts,i⟩ = .ok (ds,u)) :
    u = ⟨ts,ts.size-1⟩ ∧ ds ≠ [] ∧ Series Eq (ProgramItem ts) i ds (ts.size-1) :=
  have _ := hf
  file_sound hs h

/-- The grammar supplies every internal stopping context. Only an actual
EOF token and a nonempty declaration sequence are needed at the top level. -/
theorem file_program_complete {ds s} (h : Series Eq (ProgramItem ts) i ds j) (hne : ds ≠ [])
    (he : At ts j .eof s) : Reads file ts i ds j :=
  Proofs.Logic.Lem.Surface.Parser.program_complete h hne he

end Parser

/-- A source-level converse without any parser premise or filter on the token stream. -/
theorem parseFileNamed_complete {filename source ts ds} (hl : tokenize filename source = .ok ts)
    (h : Parser.Series Eq (Parser.ProgramItem ts) 0 ds (ts.size-1)) (hne : ds ≠ []) :
    parseFileNamed filename source = .ok ⟨filename,source,ds⟩ :=
  Proofs.Logic.Lem.Surface.Parser.parseFileNamed_complete hl h hne

/-- Successful lexing is the only hypothesis. The equivalence compares
the entire candidate AST, including all source locations. -/
theorem parseFileNamed_iff {filename source ts f} (hl : tokenize filename source = .ok ts) :
    parseFileNamed filename source = .ok f ↔ f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      Parser.Series Eq (Parser.ProgramItem ts) 0 f.decls (ts.size-1) :=
  Proofs.Logic.Lem.Surface.Parser.parseFileNamed_iff hl

/-- Source-level equivalence, including the requirement that lexing succeeds. -/
theorem parseFileNamed_grammar {filename source f} :
    parseFileNamed filename source = .ok f ↔ f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      ∃ ts, tokenize filename source = .ok ts ∧ Parser.Series Eq (Parser.ProgramItem ts) 0 f.decls (ts.size-1) :=
  Proofs.Logic.Lem.Surface.Parser.parseFileNamed_grammar

/-- Rejection of lexically valid input. This does not specify the diagnostic. -/
theorem parseFileNamed_error_iff {filename source ts} (hl : tokenize filename source = .ok ts) :
    (∃ d, parseFileNamed filename source = .error d) ↔
      (¬ ∃ ds, ds ≠ [] ∧ Parser.Series Eq (Parser.ProgramItem ts) 0 ds (ts.size-1)) :=
  Proofs.Logic.Lem.Surface.Parser.parseFileNamed_error_iff hl

/-- Compatibility with the earlier directive-free fragment. -/
theorem parseFileNamed_program_iff {filename source ts f} (hl : tokenize filename source = .ok ts)
    (hf : ∀ d ∈ f.decls, Parser.ProgramDecl d.val) :
    parseFileNamed filename source = .ok f ↔ f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      Parser.Series Eq (Parser.ProgramItem ts) 0 f.decls (ts.size-1) :=
  have _ := hf
  parseFileNamed_iff hl

/-- The previous symbol filter yields an equivalence for the original module grammar. -/
theorem parseFileNamed_modules_iff {filename source ts f} (hl : tokenize filename source = .ok ts)
    (hf : Parser.moduleFragment ts = true) :
    parseFileNamed filename source = .ok f ↔ f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      Parser.Series Eq (Parser.ModuleItem ts) 0 f.decls (ts.size-1) := by
  refine ⟨parseFileNamed_modules hl hf,?_⟩
  rintro ⟨rfl,rfl,hne,hs⟩
  exact parseFileNamed_complete hl hs.program hne

end Silmaril.Logic.Lem.Surface
