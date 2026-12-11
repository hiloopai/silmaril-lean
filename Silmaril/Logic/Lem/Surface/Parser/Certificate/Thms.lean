module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Source.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Types
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Modules
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Schemes
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.TypeGroups
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Leaves
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Patterns
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Expressions
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Values
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Program

/-! # Reflection of numbered Lem derivations and the selected file AST -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser.Certificate
open Lexer

variable {g : Array Production} {ts : Array Token} {syms : List String}
  {w : Witness} {i j : Nat} {vs : List Value}
  {ds : List Decl} {f : File} {filename source : String}

/-- No hypothesis about the origin, shape or size of the supplied witness. -/
theorem replay_sound (hr : replay ts w syms i = some (vs,j)) :
    Builds grammar ts syms i vs j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.sound hr

/-- Completeness is relative to the numbered grammar with its Surface actions. -/
theorem replay_exists_iff :
    (∃ w, replay ts w syms i = some (vs,j)) ↔ Builds grammar ts syms i vs j :=
  ⟨fun ⟨_,h⟩ => replay_sound h, Proofs.Logic.Lem.Surface.Parser.Certificate.complete⟩

/-- Erasure to leftmost rewriting, with no assumption about conflict resolution. -/
theorem Builds.generates (h : Builds g ts syms i vs j) : Generates g ts syms i j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.generates h

theorem Generates.bounds (h : Generates g ts syms i j) (hi : i ≤ ts.size) :
    i ≤ j ∧ j ≤ ts.size :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.bounds h hi

theorem reconstruct_iff : reconstruct ts w = some ds ↔
    replay ts w ["file"] 0 = some ([.decls ds],ts.size) :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.reconstruct_iff

theorem check_iff : check w f = true ↔ ∃ ts : Array Token,
    ScanSyntax {file := f.filename} .adjacent f.source.toList (.ok ts.toList) ∧
    replay ts w ["file"] 0 = some ([.decls f.decls],ts.size) :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.check_iff

/-- Exact located AST, including all declarations and children, over a
grammatical character partition. Does not assert that a parser selects it. -/
theorem check_exists_iff : (∃ w, check w f = true) ↔ ∃ ts : Array Token,
    ScanSyntax {file := f.filename} .adjacent f.source.toList (.ok ts.toList) ∧
    Builds grammar ts ["file"] 0 [.decls f.decls] ts.size :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.check_exists

theorem parse_iff : parse filename source w = some f ↔
    parseFileNamed filename source = .ok f ∧ check w f = true :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.parse_iff

/-- Exact intersection on the same tokens and located tree. ProgramItem
ends just before EOF. The numbered file production consumes EOF. -/
theorem parse_exists_iff : (∃ w, parse filename source w = some f) ↔
    f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      ∃ ts : Array Token, ScanSyntax {file := filename} .adjacent source.toList (.ok ts.toList) ∧
        Series Eq (ProgramItem ts) 0 f.decls (ts.size-1) ∧
        Builds grammar ts ["file"] 0 [.decls f.decls] ts.size :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.parse_exists

/-- No two certificates can change the ordinary parser's choice. -/
theorem parse_unique {w' f'} (h : parse filename source w = some f)
    (h' : parse filename source w' = some f') : f = f' :=
  Except.ok.inj ((parse_iff.mp h).1.symm.trans (parse_iff.mp h').1)

/-- With fixed text and witness, no mutation of even a single AST field passes. -/
theorem check_decls_iff (h : check w f = true) : check w {f with decls := ds} = true ↔ ds = f.decls :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.mutation h

/-- Ordinary parser success always has a numbered witness for exactly the
selected tree. The input, declarations and nesting depth are unrestricted. -/
theorem parse_certificate_iff :
    (∃ w, parse filename source w = some f) ↔ parseFileNamed filename source = .ok f :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.parse_certificate

/-- Both grammars and the original characters determine the selected file.
The reverse implication uses the ordinary selection constraints. -/
theorem parseFileNamed_selected_iff :
    parseFileNamed filename source = .ok f ↔ Selected grammar (filename,source) f :=
  parse_certificate_iff.symm.trans parse_exists_iff

/-- Parse once, retaining evidence about the located tree. The proof is
erased at runtime. No trace is calculated, stored or requested. -/
@[expose] def parseCertified (filename source : String) :
    Except Diagnostic {f // Selected grammar (filename,source) f} :=
  match h : parseFileNamed filename source with
  | .error d => .error d
  | .ok f => .ok ⟨f, parseFileNamed_selected_iff.mp h⟩

/-- Erasure preserves every result, including the original diagnostic. -/
theorem parseCertified_erase :
    (parseCertified filename source).map Subtype.val = parseFileNamed filename source := by
  unfold parseCertified
  split <;> simp_all [Except.map]

/-- One-way soundness for the independent numbered grammar. A successful
ordinary parse suffices, with no supplied witness or fuel hypothesis. -/
theorem parseFileNamed_builds (h : parseFileNamed filename source = .ok f) :
    ∃ ts : Array Token, ScanSyntax {file := filename} .adjacent source.toList (.ok ts.toList) ∧
      Builds grammar ts ["file"] 0 [.decls f.decls] ts.size ∧ Generates grammar ts ["file"] 0 ts.size := by
  obtain ⟨_,_,_,ts,hs,_,ht⟩ := parseFileNamed_selected_iff.mp h
  exact ⟨ts,hs,ht,ht.generates⟩

/-- With fixed input, no alternative witness can certify a mutation of
the selected file, including positions or nested members. -/
theorem selected_iff {candidate} (h : parseFileNamed filename source = .ok f) :
    (∃ w, parse filename source w = some candidate) ↔ candidate = f := by
  rw [parse_certificate_iff, h, Except.ok.injEq, eq_comm]

section Composition
variable {k l m : Nat} {s : Span}

theorem Builds.append {ys us} (hx : Builds g ts syms i vs j) (hy : Builds g ts ys j us k) :
    Builds g ts (syms ++ ys) i (vs ++ us) k :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.append hx hy

theorem extent_eq (h : Covers ts i j s) : extent ts i j = s :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.extent_eq h

theorem name_builds {x} (h : NameSyntax ts i x j) : Builds grammar ts ["x"] i [.name x] j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.name h

theorem path_builds {p} (h : PathSyntax ts i p j) : Builds grammar ts ["id"] i [.path p] j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.path h

theorem length_builds {level x} (h : LengthSyntax (At ts) level i x j) :
    Builds grammar ts [lengthSymbol level] i [.len x] j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.length h

theorem type_builds {level t} (h : TypeSyntax ts level i t j) :
    Builds grammar ts [typeSymbol level] i [.ty t] j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.types h

/-- Type parser success alone supplies a witness over the consumed interval. -/
theorem ty_certificate {t} (h : Reads ty ts i t j) :
    ∃ w, replay ts w ["typ"] i = some ([.ty t],j) :=
  replay_exists_iff.mpr (type_builds (ty_sound h).2.1)

theorem scheme_builds {x} (h : SchemeSyntax ts i x j) :
    Builds grammar ts ["typschm"] i [.scheme x] j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.scheme h

theorem typeDef_builds {x} (h : TypeDefSyntax ts i x j) :
    Builds grammar ts ["td"] i [.td x] j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.typeDef h

theorem targets_builds {x} (h : TargetsSyntax ts i x j) :
    Builds grammar ts ["targets_opt"] i [.selector x] j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.selector h

/-- Token arrays supplied by hand can contain a single unit literal.
Actual Lem sources spell it with two delimiters. -/
theorem no_unit_token {p gap cs} (h : ScanSyntax p gap cs (.ok ts.toList)) :
    ∀ i s, ¬ At ts i (.literal .unit) s :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.no_unit h

theorem pattern_builds {l x} (hu : ∀ i s, ¬ At ts i (.literal .unit) s)
    (h : PatternSyntax ts l i x j) : Builds grammar ts [patternSymbol l] i [.pat x] j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.pattern hu h

theorem expr_builds {x} (hu : ∀ i s, ¬ At ts i (.literal .unit) s)
    (h : ExprSyntax ts .full i x j) : Builds grammar ts ["exp"] i [.expr x] j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.expr hu h

theorem field_builds {x} (hu : ∀ i s, ¬ At ts i (.literal .unit) s)
    (h : ExprSyntax ts .field i x j) : Builds grammar ts ["field_exp"] i [.expr x] j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.fieldExpr hu h

theorem Item.ofProgram {d} (hu : ∀ i s, ¬ At ts i (.literal .unit) s)
    (h : ProgramItem ts i d j) : Item ts i d j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.programItem hu h

/-- Preserve every declaration boundary, including optional separators. -/
theorem program_builds (hu : ∀ i s, ¬ At ts i (.literal .unit) s)
    (h : Series Eq (ProgramItem ts) i ds j) : Series Eq (Item ts) i ds j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.programSeries hu h

theorem Item.spec {x a t} (hv : SymbolAt ts i "val") (hx : NameSyntax ts (i+1) x j)
    (ha : AsciiSyntax ts j a k) (hc : SymbolAt ts k ":")
    (ht : Builds grammar ts ["typschm"] (k+1) [.scheme t] l)
    (hr : DeclRange ts i l m s) : Item ts i ⟨s,.spec x a t⟩ m :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.spec hv hx ha hc ht hr

theorem Item.moduleDef {x} (hm : SymbolAt ts i "module") (hx : NameSyntax ts (i+1) x j)
    (hc : x.val.toList.head?.any Char.isUpper = true) (he : SymbolAt ts j "=")
    (hs : SymbolAt ts (j+1) "struct") (hn : ds ≠ []) (items : Series Eq (Item ts) (j+2) ds k)
    (hf : SymbolAt ts k "end") (hr : DeclRange ts i (k+1) l s) :
    Item ts i ⟨s,.moduleDef x ds⟩ l :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.body hm hx hc he hs hn items hf hr

theorem Item.ofModule {d} (h : ModuleItem ts i d j) : Item ts i d j :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.moduleItem h

theorem file_builds (h : Series Eq (Item ts) i ds j) (hn : ds ≠ []) (he : At ts j .eof s) :
    Builds grammar ts ["file"] i [.decls ds] (j+1) :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.file h hn he

/-- Local declaration proofs suffice for a mixed file. -/
theorem parse_of_items (hl : tokenize filename source = .ok ts)
    (hp : parseFileNamed filename source = .ok f)
    (hs : Series Eq (Item ts) 0 f.decls (ts.size-1)) : ∃ w, parse filename source w = some f :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.fromItems hl hp hs

/-- For the lexical module fragment every ordinary parse can be certified,
including arbitrary nesting and unquantified specifications. -/
theorem module_fragment_iff (hl : tokenize filename source = .ok ts)
    (hf : moduleFragment ts = true) :
    (∃ w, parse filename source w = some f) ↔ parseFileNamed filename source = .ok f :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.modules hl hf

end Composition
end Silmaril.Logic.Lem.Surface.Parser.Certificate
