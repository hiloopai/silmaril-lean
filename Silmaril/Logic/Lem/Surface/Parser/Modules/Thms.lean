module

public import Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Declarations
public import Silmaril.Logic.Lem.Surface.Parser.Modules.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Types.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Modules

/-! # Source and AST guarantees for Lem module files -/

public section
namespace Silmaril.Logic.Lem.Surface
open Lexer

namespace Parser

variable {ts : Array Token} {i j : Nat}

theorem At.eof_index {source : String} {s} (h : At ts i .eof s)
    (hs : Lexer.Stream 0 source.toList ts.toList) : i = ts.size-1 :=
  Proofs.Logic.Lem.Surface.Parser.eof_index hs h

/-- Source order of any two nonoverlapping token intervals. -/
theorem Covers.before {source : String} {s t k l} (ha : Covers ts i j s) (hb : Covers ts k l t)
    (hle : j ≤ k) (hs : Lexer.Stream 0 source.toList ts.toList) :
    s.stop.offset ≤ t.start.offset :=
  Proofs.Logic.Lem.Surface.Parser.covers_before hs ha hb hle

theorem ModuleItem.range {d} (h : ModuleItem ts i d j) : ∃ k, DeclRange ts i k j d.span :=
  Proofs.Logic.Lem.Surface.Parser.item_range h

/-- Applies equally to the outer file and to the body of a nested module. -/
theorem Series.module_member {ds d} (h : Series Eq (ModuleItem ts) i ds j) (hm : d ∈ ds) :
    ∃ a b, i ≤ a ∧ b ≤ j ∧ ModuleItem ts a d b :=
  Proofs.Logic.Lem.Surface.Parser.block_member h hm

theorem Series.modules_ordered {source : String} {ds} (h : Series Eq (ModuleItem ts) i ds j)
    (hs : Lexer.Stream 0 source.toList ts.toList) :
    ds.Pairwise (fun d e => d.span.stop.offset ≤ e.span.start.offset) :=
  Proofs.Logic.Lem.Surface.Parser.block_ordered hs h

/-- The cursor stops at the unique real EOF, never at a default out-of-bounds token. -/
theorem file_modules {source : String} {ds u} (hs : Lexer.Stream 0 source.toList ts.toList)
    (hf : moduleFragment ts = true) (h : file.run ⟨ts,i⟩ = .ok (ds,u)) :
    u = ⟨ts,ts.size-1⟩ ∧ ds ≠ [] ∧ Series Eq (ModuleItem ts) i ds (ts.size-1) :=
  Proofs.Logic.Lem.Surface.Parser.file_sound hs hf h

end Parser

/-- For arbitrary Lem files, success preserves the input and supplies a nonempty
declaration sequence obtained from the actual lexer and token parser. -/
theorem parseFileNamed_output {filename source f} (h : parseFileNamed filename source = .ok f) :
    f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      ∃ ts u, tokenize filename source = .ok ts ∧ Parser.file.run ⟨ts,0⟩ = .ok (f.decls,u) :=
  Proofs.Logic.Lem.Surface.Parser.parseFileNamed_output h

/-- Every successful source file within the lexical fragment has a derivation
for the returned AST over the entire interval before EOF. -/
theorem parseFileNamed_modules {filename source ts f} (hl : tokenize filename source = .ok ts)
    (hf : Parser.moduleFragment ts = true) (h : parseFileNamed filename source = .ok f) :
    f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      Parser.Series Eq (Parser.ModuleItem ts) 0 f.decls (ts.size-1) :=
  Proofs.Logic.Lem.Surface.Parser.parseFileNamed_modules hl hf h

end Silmaril.Logic.Lem.Surface
