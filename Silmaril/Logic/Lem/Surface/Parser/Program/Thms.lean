module

public import Silmaril.Logic.Lem.Surface.Parser.Program.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Modules.Thms
public import Silmaril.Logic.Lem.Surface.Parser.TypeGroups.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Targets
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Values
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Program
import Silmaril.Proofs.Logic.Lem.Surface.Parser.ProgramComplete

/-! # Source and AST equivalence for Lem modules, type definitions, values and claims -/

public section
namespace Silmaril.Logic.Lem.Surface
open Lexer

namespace Parser

variable {ts : Array Token} {i j : Nat} {u : Cursor}

theorem targets_sound {f} (h : targets.run ⟨ts,i⟩ = .ok (f,u)) :
    u.tokens = ts ∧ TargetsSyntax ts i f u.index :=
  Proofs.Logic.Lem.Surface.Parser.targets_sound h

theorem targets_complete {f} (h : TargetsSyntax ts i f j)
    (hne : ¬ SymbolAt ts j "non_exec") (hpos : ¬ SymbolAt ts j "{") (hneg : ¬ SymbolAt ts j "~{") :
    Reads targets ts i f j :=
  Proofs.Logic.Lem.Surface.Parser.targets_complete h hne hpos hneg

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

theorem file_program {source : String} {ds} (hs : Lexer.Stream 0 source.toList ts.toList)
    (hf : ∀ d ∈ ds, ProgramDecl d.val) (h : file.run ⟨ts,i⟩ = .ok (ds,u)) :
    u = ⟨ts,ts.size-1⟩ ∧ ds ≠ [] ∧ Series Eq (ProgramItem ts) i ds (ts.size-1) :=
  Proofs.Logic.Lem.Surface.Parser.program_sound hs hf h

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

/-- Restrict the declaration constructors of the candidate AST, including
nested modules. All expression, pattern and type productions remain available. -/
theorem parseFileNamed_program_iff {filename source ts f} (hl : tokenize filename source = .ok ts)
    (hf : ∀ d ∈ f.decls, Parser.ProgramDecl d.val) :
    parseFileNamed filename source = .ok f ↔ f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      Parser.Series Eq (Parser.ProgramItem ts) 0 f.decls (ts.size-1) :=
  Proofs.Logic.Lem.Surface.Parser.parseFileNamed_program_iff hl hf

/-- The previous symbol filter yields an equivalence for the original module grammar. -/
theorem parseFileNamed_modules_iff {filename source ts f} (hl : tokenize filename source = .ok ts)
    (hf : Parser.moduleFragment ts = true) :
    parseFileNamed filename source = .ok f ↔ f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      Parser.Series Eq (Parser.ModuleItem ts) 0 f.decls (ts.size-1) := by
  refine ⟨parseFileNamed_modules hl hf,?_⟩
  rintro ⟨rfl,rfl,hne,hs⟩
  exact parseFileNamed_complete hl hs.program hne

end Silmaril.Logic.Lem.Surface
