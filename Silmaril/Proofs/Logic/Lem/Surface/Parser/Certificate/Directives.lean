module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Directives.Defs
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Types
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Schemes
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Expressions
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Values

/-! # Numbered derivations of target representations and filtered directives -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {ts : Array Token} {i j k : Nat}
set_option maxRecDepth 5000

private theorem termComponent {b : Bool} (h : SymbolAt ts i (if b then "function" else "field")) :
    Builds grammar ts ["component_term"] i [.component (if b then .function else .field)] (i+1) := by
  cases b
  · exact build 269 (mark "Field" h rfl .nil) rfl rfl
  · exact build 268 (mark "Function_" h rfl .nil) rfl rfl

private theorem typeComponent (h : SymbolAt ts i "type") :
    Builds grammar ts ["component_type"] i [.component .ty] (i+1) :=
  build 270 (mark "Type" h rfl .nil) rfl rfl

private theorem component {c} (h : SymbolAt ts i (componentWord c)) :
    Builds grammar ts ["component"] i [.component c] (i+1) := by
  cases c with
  | function => exact build 271 (termComponent (b := true) h) rfl rfl
  | field => exact build 271 (termComponent (b := false) h) rfl rfl
  | ty => exact build 272 (typeComponent h) rfl rfl
  | mod => exact build 273 (mark "Module_" h rfl .nil) rfl rfl

private theorem terminationSetting {b : Bool} (h : SymbolAt ts i (if b then "automatic" else "manual")) :
    Builds grammar ts ["termination_setting"] i [.setting b] (i+1) := by
  cases b
  · exact build 275 (mark "Manual" h rfl .nil) rfl rfl
  · exact build 274 (mark "Automatic" h rfl .nil) rfl rfl

private theorem exhaustivity {b : Bool} (h : SymbolAt ts i (if b then "exhaustive" else "inexhaustive")) :
    Builds grammar ts ["exhaustivity_setting"] i [.setting b] (i+1) := by
  cases b
  · exact build 277 (mark "Inexhaustive" h rfl .nil) rfl rfl
  · exact build 276 (mark "Exhaustive" h rfl .nil) rfl rfl

private theorem eliminator {x} (h : OptionalPath ts i x j) :
    Builds grammar ts ["elim_opt"] i [.elim x] j := by
  cases h with
  | none => exact build 278 .nil rfl rfl
  | some p => exact build 279 (path p) rfl rfl

private theorem paramList {xs} (h : Series Eq (ParamSyntax ts) i xs j) :
    Builds grammar ts ["tnvar_list"] i [.params xs] j := by
  induction h with
  | nil => exact build 280 .nil rfl rfl
  | cons eq p _ ih => cases eq; exact build 281 (cons (param p) ih) rfl rfl

private theorem fixityDecl {f} (h : FixitySyntax ts i f j) :
    Builds grammar ts ["fixity_decl"] i [.fixity f] j := by
  cases h with
  | default => exact build 285 .nil rfl rfl
  | right op hn =>
    obtain ⟨⟨_,_,⟨_,ht⟩,hd⟩,hb⟩ := hn
    refine build 282 (mark "RightAssoc" op rfl (.shift ht (decimal_tag hd) .nil)) rfl ?_
    rw [show applyAction 282 = fixity .right from rfl]
    simp [fixity,hb]
  | left op hn =>
    obtain ⟨⟨_,_,⟨_,ht⟩,hd⟩,hb⟩ := hn
    refine build 283 (mark "LeftAssoc" op rfl (.shift ht (decimal_tag hd) .nil)) rfl ?_
    rw [show applyAction 283 = fixity .left from rfl]
    simp [fixity,hb]
  | nonAssoc op hn =>
    obtain ⟨⟨_,_,⟨_,ht⟩,hd⟩,hb⟩ := hn
    refine build 284 (mark "NonAssoc" op rfl (.shift ht (decimal_tag hd) .nil)) rfl ?_
    rw [show applyAction 284 = fixity .nonAssoc from rfl]
    simp [fixity,hb]

private theorem rep (hu : ∀ i s, ¬ At ts i (.literal .unit) s) {x} (h : TermRepSyntax ts i x j) :
    Builds grammar ts ["target_rep_rhs_term"] i [.rep x] j := by
  cases h with
  | undefined => exact build 286 .nil rfl rfl
  | operator s f b =>
    obtain ⟨⟨_,_,ht⟩,rfl⟩ := b
    exact build 287 (mark "Infix" s rfl (cons (fixityDecl f) (.shift (sym := "BacktickString") ht rfl .nil))) rfl rfl
  | replacement x => exact build 288 (expr hu x) rfl rfl
  | special s t xs =>
    obtain ⟨_,_,_,ht⟩ := t
    exact build 289 (mark "Special" s rfl (.shift (sym := "String") ht rfl (exprs hu xs))) rfl rfl

private theorem repParams {xs} (h : Series Eq (RepParam ts) i xs j) :
    Builds grammar ts ["x_ls"] i [.names xs] j := by
  induction h with
  | nil => exact build 291 .nil rfl rfl
  | cons eq p _ ih =>
    cases eq
    obtain ⟨⟨_,ht⟩,rfl⟩ := p
    exact build 292 (.shift (sym := "X") ht rfl ih) rfl rfl

private theorem sort {x} (h : SortSyntax ts i x j) : Builds grammar ts ["sort"] i [.sort x] j := by
  cases h with
  | wild s => exact build 293 (mark "Under" s rfl .nil) rfl rfl
  | named b =>
    obtain ⟨⟨_,_,ht⟩,rfl⟩ := b
    exact build 294 (.shift (sym := "BacktickString") ht rfl .nil) rfl rfl

private theorem sorts {xs} (h : Series Eq (SortSyntax ts) i xs j) :
    Builds grammar ts ["sorts"] i [.sorts xs] j := by
  induction h with
  | nil => exact build 295 .nil rfl rfl
  | cons eq p _ ih => cases eq; exact build 296 (cons (sort p) ih) rfl rfl

private theorem semiPaths {xs} (h : Semis ts (PathSyntax ts) i xs j) :
    Builds grammar ts ["semi_ids"] i [.paths xs] j := by
  cases xs with
  | nil => cases h; exact build 360 .nil rfl rfl
  | cons =>
    refine build 361 (syms := ["semi_ids_help"]) (vs := [.paths _]) ?_ rfl rfl
    exact semis (fun x => build 357 (path x) rfl rfl)
      (fun x s => build 358 (cons (path x) (mark "Semi" s rfl .nil)) rfl rfl)
      (fun x s y => build 359 (cons (path x) (mark "Semi" s rfl y)) rfl rfl) h (by simp)

theorem directive (hu : ∀ i s, ¬ At ts i (.literal .unit) s) {d}
    (a : SymbolAt ts i "declare") (h : DirectiveSyntax ts (i+1) d j) :
    Builds grammar ts ["def"] i [.decl ⟨extent ts i j,.directive d⟩] j := by
  refine build 335 (syms := ["declaration"]) (vs := [.decl _]) ?_ rfl rfl
  cases h with
  | flag f x eq y =>
    exact build 304 (mark "Declare" a rfl (mark "SetFlag" f rfl (cons (name x) (mark "Eq" eq rfl (name y))))) rfl rfl
  | single t d =>
    have head := mark "Declare" a rfl (target t)
    cases d with
    | sorts b p eq xs =>
      exact build 303 (append head (mark "TargetSorts" b rfl (cons (path p) (mark "Eq" eq rfl (sorts xs))))) rfl rfl
    | typeRep b c p ps eq x =>
      have rhs := build 290 (sym := "target_rep_rhs_type") (v := .ty _) (types x) rfl rfl
      have tail := cons (path p) (cons (params ps) (mark "Eq" eq rfl rhs))
      exact build 302 (append head (mark "TargetRep" b rfl (cons (typeComponent c) tail))) rfl rfl
    | termRep b c p ps eq x =>
      have tail := cons (path p) (cons (repParams ps) (mark "Eq" eq rfl (rep hu x)))
      exact build 301 (append head (mark "TargetRep" b rfl (cons (termComponent c) tail))) rfl rfl
  | filtered f d =>
    have head := mark "Declare" a rfl (selector f)
    cases d with
    | currentModule b m eq x =>
      exact build 298 (append head (mark "Rename" b rfl (mark "Module_" m rfl (mark "Eq" eq rfl (name x))))) rfl rfl
    | rename b c p eq x =>
      have tail := cons (component c) (cons (path p) (mark "Eq" eq rfl (name x)))
      exact build 299 (append head (mark "Rename" b rfl tail)) rfl rfl
    | ascii b c p eq x =>
      obtain ⟨⟨_,_,ht⟩,rfl⟩ := x
      have tail := cons (path p) (mark "Eq" eq rfl (.shift (sym := "BacktickString") ht rfl .nil))
      exact build 300 (append head (mark "AsciiRep" b rfl (cons (component c) tail))) rfl rfl
    | message b p eq x =>
      obtain ⟨_,_,_,ht⟩ := x
      have tail := cons (path p) (mark "Eq" eq rfl (.shift (sym := "String") ht rfl .nil))
      exact build 297 (append head (mark "CompileMessage" b rfl tail)) rfl rfl
    | termination b p eq x =>
      have tail := cons (path p) (mark "Eq" eq rfl (terminationSetting x))
      exact build 305 (append head (mark "TerminationArgument" b rfl tail)) rfl rfl
    | patterns b f p ps eq l cs r e =>
      have mid := mark "PatternMatch" b rfl (cons (exhaustivity f) (cons (path p) (paramList ps)))
      have tail := mark "Eq" eq rfl (mark "Lsquare" l rfl (cons (semiPaths cs) (mark "Rsquare" r rfl (eliminator e))))
      exact build 306 (append (append head mid) tail) rfl rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
