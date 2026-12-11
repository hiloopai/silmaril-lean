module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Program.Defs
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Types
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Schemes
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Patterns
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Expressions

/-! # Target selectors, value definitions, classes, instances and claims -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {ts : Array Token} {i j k : Nat}
set_option maxRecDepth 5000

theorem target {t} (h : TargetSyntax ts i t j) : Builds grammar ts ["target"] i [.target t] j := by
  obtain ⟨⟨_,_,ht⟩,rfl⟩ := h
  exact build 260 (.shift (sym := "X") ht rfl .nil) rfl (by cases t <;> rfl)

private theorem targets {xs} (h : Separated ts ";" (TargetSyntax ts) i xs j) :
    Builds grammar ts ["targets"] i [.targets xs] j :=
  separated (fun t => build 261 (target t) rfl rfl)
    (fun t s y => build 262 (cons (target t) (mark "Semi" s rfl y)) rfl rfl) h

theorem selector {f} (h : TargetsSyntax ts i f j) : Builds grammar ts ["targets_opt"] i [.selector f] j := by
  cases h with
  | all => exact build 263 .nil rfl rfl
  | empty a b => exact build 264 (mark "Lcurly" a rfl (mark "Rcurly" b rfl .nil)) rfl rfl
  | only a ts b => exact build 265 (mark "Lcurly" a rfl (cons (targets ts) (mark "Rcurly" b rfl .nil))) rfl rfl
  | except a ts b => exact build 266 (mark "NegLcurly" a rfl (cons (targets ts) (mark "Rcurly" b rfl .nil))) rfl rfl
  | nonExec a => exact build 267 (mark "NonExec" a rfl .nil) rfl rfl

private theorem method {m} (h : MethodSyntax ts i m j) :
    Builds grammar ts ["class_val_spec"] i [.method m] j := by
  cases h with
  | method v f x a c t =>
    have head := mark "Val" v rfl (cons (selector f) (name x))
    have tail := mark "Colon" c rfl (types t)
    cases a with
    | none => exact build 256 (append head tail) rfl rfl
    | some l b r =>
      obtain ⟨_,ht⟩ := b
      exact build 257 (append head (mark "Lsquare" l rfl
        (.shift (sym := "BacktickString") ht rfl (mark "Rsquare" r rfl tail)))) rfl rfl

private theorem methods {ms} (h : Series Eq (MethodSyntax ts) i ms j) (hn : ms ≠ []) :
    Builds grammar ts ["class_val_specs"] i [.methods ms] j := by
  induction h with
  | nil => contradiction
  | cons eq a tail ih =>
    cases eq
    cases tail with
    | nil => exact build 258 (method a) rfl rfl
    | cons => exact build 259 (cons (method a) (ih (by simp))) rfl rfl

variable (hu : ∀ i s, ¬ At ts i (.literal .unit) s)
include hu

private theorem clause {b} (h : ClauseSyntax ts false i b j) :
    Builds grammar ts ["letbind"] i [.binding b] j := by
  cases h with
  | bind a t eq e => exact binding hu a t eq (expr hu e)

private theorem recClause {b} (h : ClauseSyntax ts true i b j) :
    Builds grammar ts ["funcl"] i [.binding b] j ∧ Builds grammar ts ["funcls"] i [.bindings [b]] j := by
  cases h with
  | bind a t eq e =>
    cases a with
    | function x hn ps =>
      have args := cons (name x) (cons (parameters hu ps hn) (cons (annotation t) (mark "Eq" eq rfl (expr hu e))))
      exact ⟨build 209 args rfl rfl,build 210 args rfl rfl⟩

private theorem recClauses {bs} (h : Separated ts "and" (ClauseSyntax ts true) i bs j) :
    Builds grammar ts ["funcls"] i [.bindings bs] j :=
  separated (fun b => (recClause hu b).2)
    (fun b s y => build 211 (cons (recClause hu b).1 (mark "And" s rfl y)) rfl rfl) h

theorem value {v} (h : ValueSyntax ts i v j) : Builds grammar ts ["val_def"] i [.defn v] j := by
  cases h with
  | plain s f b => exact build 311 (mark "Let_" s rfl (cons (selector f) (clause hu b))) rfl rfl
  | recursive s r f bs =>
    exact build 312 (mark "Let_" s rfl (mark "Rec" r rfl (cons (selector f) (recClauses hu bs)))) rfl rfl
  | inline s r f b =>
    exact build 313 (mark "Let_" s rfl (mark "Inline" r rfl (cons (selector f) (clause hu b)))) rfl rfl
  | transform s r f b =>
    exact build 314 (mark "Let_" s rfl (mark "Lem_transform" r rfl (cons (selector f) (clause hu b)))) rfl rfl

private theorem values {vs} (h : Series Eq (ValueSyntax ts) i vs j) (hn : vs ≠ []) :
    Builds grammar ts ["val_defs"] i [.defns vs] j := by
  induction h with
  | nil => contradiction
  | cons eq a tail ih =>
    cases eq
    cases tail with
    | nil => exact build 315 (value hu a) rfl rfl
    | cons => exact build 316 (cons (value hu a) (ih (by simp))) rfl rfl

theorem classBlock {d} (h : ClassBlock ts i d j) :
    Builds grammar ts ["def"] i [.decl ⟨extent ts i j,d⟩] j := by
  cases h with
  | cls c b l x p r hn ms z =>
    have tail := mark "Lparen" l rfl (cons (name x) (cons (param p) (mark "Rparen" r rfl
      (cons (methods ms hn) (mark "End" z rfl .nil)))))
    cases b with
    | plain => exact build 330 (mark "Class_" c rfl tail) rfl rfl
    | inline s => exact build 331 (mark "Class_" c rfl (mark "Inline" s rfl tail)) rfl rfl
  | @inst _ _ _ _ b _ _ _ _ s q l c t r hn vs z =>
    have tail := cons (instScheme q l c t r) (cons (values hu vs hn) (mark "End" z rfl .nil))
    cases b
    · exact build 332 (mark "Inst" s rfl tail) rfl rfl
    · exact build 333 (mark "Inst_default" s rfl tail) rfl rfl

omit hu in
private theorem claimKind {c} (h : SymbolAt ts i (claimWord c)) :
    Builds grammar ts ["lemma_typ"] i [.claim c] (i+1) := by
  cases c with
  | lemma => exact build 307 (mark "Lemma" h rfl .nil) rfl rfl
  | «theorem» => exact build 308 (mark "Theorem" h rfl .nil) rfl rfl
  | assertion => exact build 309 (mark "Assert" h rfl .nil) rfl rfl

theorem claim {l c f x e} (h : SymbolAt ts i (claimWord c)) (s : TargetsSyntax ts (i+1) f j)
    (n : NameSyntax ts j x k) (a : SymbolAt ts k ":") (b : ExprSyntax ts .full (k+1) e l) :
    Builds grammar ts ["def"] i [.decl ⟨extent ts i l,.claim c f x e⟩] l := by
  refine build 334 (syms := ["lemma"]) (vs := [.decl _]) ?_ rfl rfl
  exact build 310 (cons (claimKind h) (cons (selector s) (cons (name n) (mark "Colon" a rfl (expr hu b))))) rfl rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
