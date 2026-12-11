module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Schemes.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Types

/-! # Numbered derivations of type and length constraints -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {ts : Array Token} {i j k : Nat}
set_option maxRecDepth 5000

theorem param {x} (h : ParamSyntax ts i x j) : Builds grammar ts ["tnvar"] i [.param x] j := by
  cases h with
  | ty ht =>
    obtain ⟨_,ht⟩ := ht
    exact build 22 (.shift (sym := "Tyvar") ht rfl .nil) rfl (by simp [extent,ht]; rfl)
  | length ht =>
    obtain ⟨_,ht⟩ := ht
    exact build 23 (.shift (sym := "Nvar") ht rfl .nil) rfl (by simp [extent,ht]; rfl)

theorem params {ps} (h : Series Eq (ParamSyntax ts) i ps j) :
    Builds grammar ts ["tnvs"] i [.params ps] j := by
  induction h with
  | nil => exact build 232 .nil rfl rfl
  | cons eq p _ ih =>
    cases eq
    exact build 233 (cons (param p) ih) rfl rfl

private theorem range {r} (h : RangeSyntax ts i r j) :
    Builds grammar ts ["range"] i [.range r] j := by
  cases h with
  | fixed a s b => exact build 240 (cons (length a) (mark "Eq" s rfl (length b))) rfl rfl
  | bounded a s b => exact build 241 (cons (length a) (mark "GtEq" s rfl (length b))) rfl rfl

private theorem ranges {rs} (h : Separated ts "," (RangeSyntax ts) i rs j) :
    Builds grammar ts ["ranges"] i [.ranges rs] j :=
  separated (fun a => build 242 (range a) rfl rfl)
    (fun a s tail => build 243 (cons (range a) (mark "Comma" s rfl tail)) rfl rfl) h

private theorem constraint {c} (h : ClassSyntax ts false i c j) :
    Builds grammar ts ["c"] i [.constraint c] j := by
  cases h with
  | cls a b _ => exact build 234 (cons (path a) (param b)) rfl rfl

private theorem constraints {cs} (h : Separated ts "," (ClassSyntax ts false) i cs j) :
    Builds grammar ts ["cs"] i [.constraints cs] j :=
  separated (fun a => build 235 (constraint a) rfl rfl)
    (fun a s tail => build 236 (cons (constraint a) (mark "Comma" s rfl tail)) rfl rfl) h

theorem scheme {x} (h : SchemeSyntax ts i x j) :
    Builds grammar ts ["typschm"] i [.scheme x] j := by
  cases h with
  | body q t =>
    cases q with
    | none => exact build 244 (types t) rfl rfl
    | explicit f ps d c =>
      have head := mark "Forall" f rfl (cons (params ps) (mark "Dot" d rfl .nil))
      cases c with
      | bare _ => exact build 245 (append head (types t)) rfl rfl
      | classes cs op =>
        exact build 246 (append head (cons (constraints cs) (mark "EqGt" op rfl (types t)))) rfl rfl
      | ranges rs op =>
        exact build 247 (append head (cons (ranges rs) (mark "EqGt" op rfl (types t)))) rfl rfl
      | both cs s rs op =>
        exact build 248 (append head (cons (constraints cs) (mark "Semi" s rfl
          (cons (ranges rs) (mark "EqGt" op rfl (types t)))))) rfl rfl

private theorem instConstraint {c} (h : ClassSyntax ts true i c j) :
    Builds grammar ts ["c2"] i [.constraint c] j := by
  cases h with
  | cls p t hn =>
    obtain ⟨_,rfl⟩ := hn rfl
    cases t with
    | ty a => exact build 237 (cons (path p) (types (.ty (.product (.simple (.var a)))))) rfl rfl

private theorem instConstraints {cs} (h : Separated ts "," (ClassSyntax ts true) i cs j) :
    Builds grammar ts ["cs2"] i [.constraints cs] j :=
  separated (fun c => build 238 (instConstraint c) rfl rfl)
    (fun c s tail => build 239 (cons (instConstraint c) (mark "Comma" s rfl tail)) rfl rfl) h

private theorem instArg {t} (h : InstanceArgSyntax ts i t j) :
    Builds grammar ts ["insttyp"] i [.ty t] j := by
  cases h with
  | ty t => exact build 249 (types t) rfl rfl
  | length n => exact build 250 (length n) rfl (by rw [extent_eq ⟨n.progress,n.endpoints⟩]; rfl)

theorem instScheme {q p t l} (hq : QuantSyntax ts true i q j) (a : SymbolAt ts j "(")
    (hp : PathSyntax ts (j+1) p k) (ht : InstanceArgSyntax ts k t l) (b : SymbolAt ts l ")") :
    Builds grammar ts ["instschm"] i [.inst q p t] (l+1) := by
  have tail := mark "Lparen" a rfl (cons (path hp) (cons (instArg ht) (mark "Rparen" b rfl .nil)))
  cases hq with
  | none => exact build 251 tail rfl rfl
  | explicit f ps d c =>
    have head := mark "Forall" f rfl (cons (params ps) (mark "Dot" d rfl .nil))
    cases c with
    | bare _ => exact build 252 (append head tail) rfl rfl
    | classes cs op =>
      exact build 253 (append head (cons (instConstraints cs) (mark "EqGt" op rfl tail))) rfl rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
