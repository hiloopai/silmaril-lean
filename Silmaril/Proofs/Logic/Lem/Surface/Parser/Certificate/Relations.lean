module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Relations.Defs
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Types
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Schemes
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Expressions

/-! # Numbered relation headers, optional clauses and rules -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {ts : Array Token} {i j : Nat}
set_option maxRecDepth 5000

private theorem witness {x} (h : WitnessSyntax ts i x j) :
    Builds grammar ts ["witness_clause"] i [.optName x] j := by
  cases h with
  | none s => exact build 221 (mark "Semi" s rfl .nil) rfl rfl
  | some w t x s =>
    exact build 220 (mark "Witness" w rfl (mark "Type" t rfl (cons (name x) (mark "Semi" s rfl .nil)))) rfl rfl

private theorem checkName {x} (h : CheckSyntax ts i x j) :
    Builds grammar ts ["check_clause"] i [.optName x] j := by
  cases h with
  | none => exact build 223 .nil rfl rfl
  | some c x s => exact build 222 (mark "Check" c rfl (cons (name x) (mark "Semi" s rfl .nil))) rfl rfl

private theorem functions {xs} (h : Separated ts ";" (TypedField ts) i xs j) :
    Builds grammar ts ["functions_clause"] i [.nameTys xs] j := by
  refine separated ?_ ?_ h
  · intro _ _ _ f
    cases f with
    | field x c t => exact build 224 (cons (name x) (mark "Colon" c rfl (types t))) rfl rfl
  · intro _ _ _ _ _ f s tail
    cases f with
    | field x c t =>
      exact build 225 (cons (name x) (mark "Colon" c rfl (cons (types t) (mark "Semi" s rfl tail)))) rfl rfl

private theorem relation {r} (h : RelationSyntax ts i r j) :
    Builds grammar ts ["indreln_name"] i [.relation r] j := by
  cases h with
  | basic l x c t r =>
    exact build 226 (mark "Lsquare" l rfl (cons (name x) (mark "Colon" c rfl
      (cons (scheme t) (mark "Rsquare" r rfl .nil))))) rfl rfl
  | extended l x c t w q fs r =>
    have head := mark "Lsquare" l rfl (cons (name x) (mark "Colon" c rfl
      (cons (scheme t) (cons (witness w) (checkName q)))))
    have tail := mark "Rsquare" r rfl .nil
    rcases fs with ⟨rfl,rfl⟩ | h
    · exact build 228 (append head tail) rfl rfl
    · exact build 229 (append head (cons (functions h) tail)) rfl rfl

theorem relNames {rs} (h : Separated ts "and" (RelationSyntax ts) i rs j) :
    Builds grammar ts ["and_indreln_names"] i [.relations rs] j :=
  separated (fun r => build 230 (relation r) rfl rfl)
    (fun r s tail => build 231 (cons (relation r) (mark "And" s rfl tail)) rfl rfl) h

private theorem ruleBinders {bs} (h : Series Eq (RuleBinder ts) i bs j) :
    Builds grammar ts ["name_ts"] i [.typedNames bs] j := by
  induction h with
  | nil => exact build 212 .nil rfl rfl
  | cons eq b _ tail =>
    cases eq
    cases b with
    | plain x => exact build 213 (cons (name x) tail) rfl rfl
    | typed l f r =>
      cases f with
      | field x c t =>
        exact build 214 (mark "Lparen" l rfl (cons (name x) (mark "Colon" c rfl
          (cons (types t) (mark "Rparen" r rfl tail))))) rfl rfl

private theorem rule (hu : ∀ i s, ¬ At ts i (.literal .unit) s) {r} (h : RuleSyntax ts i r j) :
    Builds grammar ts ["indreln_clause"] i [.rule r] j := by
  cases h with
  | clause x c f bs d e a r xs =>
    have head := cons (name x) (mark "Colon" c rfl (mark "Forall" f rfl (ruleBinders bs)))
    have tail := mark "Dot" d rfl (cons (expr hu e) (mark "EqEqGt" a rfl (cons (name r) (exprs hu xs))))
    exact build 217 (append head tail) rfl rfl

theorem rules (hu : ∀ i s, ¬ At ts i (.literal .unit) s) {rs} (h : Separated ts "and" (RuleSyntax ts) i rs j) :
    Builds grammar ts ["and_indreln_clauses"] i [.rules rs] j :=
  separated (fun r => build 218 (rule hu r) rfl rfl)
    (fun r s tail => build 219 (cons (rule hu r) (mark "And" s rfl tail)) rfl rfl) h

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
