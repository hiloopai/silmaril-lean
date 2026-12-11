module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Types
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Leaves

/-! # Numbered derivations for all pattern tiers -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {ts : Array Token} {i j k : Nat}
set_option maxRecDepth 5000

private abbrev PBuild (ts : Array Token) (level : PatternLevel) (i : Nat) (p : Pattern) (j : Nat) :=
  Builds grammar ts [patternSymbol level] i [.pat p] j

private abbrev FBuild (ts : Array Token) (i : Nat) (f : Path × Pattern) (j : Nat) :=
  Builds grammar ts ["fpat"] i [.fpat f] j

private theorem atomic {ps} (h : Series Eq (PBuild ts .atom) i ps j) (hn : ps ≠ []) :
    Builds grammar ts ["atomic_pats"] i [.pats ps] j := by
  induction h with
  | nil => contradiction
  | cons eq p tail ih =>
    cases eq
    cases tail with
    | nil => exact build 73 p rfl rfl
    | cons => exact build 74 (cons p (ih (by simp))) rfl rfl

private theorem atomicTwo {ps} (h : Series Eq (PBuild ts .atom) i ps j) (hn : 2 ≤ ps.length) :
    Builds grammar ts ["atomic_pats_two"] i [.pats ps] j := by
  induction h with
  | nil => simp at hn
  | cons eq p tail ih =>
    cases eq
    cases tail with
    | nil => simp at hn
    | cons eq q rest =>
      cases eq
      cases rest with
      | nil => exact build 75 (cons p q) rfl rfl
      | cons => exact build 76 (cons p (ih (by simp))) rfl rfl

private theorem listPats {ps} (h : Semis ts (PBuild ts .pat) i ps j) :
    Builds grammar ts ["semi_pats"] i [.pats ps] j := by
  cases ps with
  | nil => cases h; exact build 87 .nil rfl rfl
  | cons =>
    refine build 88 (syms := ["semi_pats_help"]) (vs := [.pats _]) ?_ rfl rfl
    exact semis (fun x => build 84 x rfl rfl) (fun x s => build 85 (cons x (mark "Semi" s rfl .nil)) rfl rfl)
      (fun x s y => build 86 (cons x (mark "Semi" s rfl y)) rfl rfl) h (by simp)

private theorem vecPats {ps} (h : Semis ts (PBuild ts .atom) i ps j) (hn : ps ≠ []) :
    Builds grammar ts ["semi_pats_atomic"] i [.pats ps] j :=
  semis (fun x => build 81 x rfl rfl) (fun x s => build 82 (cons x (mark "Semi" s rfl .nil)) rfl rfl)
    (fun x s y => build 83 (cons x (mark "Semi" s rfl y)) rfl rfl) h hn

private theorem recPats {ps} (h : Semis ts (FBuild ts) i ps j) (hn : ps ≠ []) :
    Builds grammar ts ["fpats"] i [.fpats ps] j :=
  semis (fun x => build 92 x rfl rfl) (fun x s => build 93 (cons x (mark "Semi" s rfl .nil)) rfl rfl)
    (fun x s y => build 94 (cons x (mark "Semi" s rfl y)) rfl rfl) h hn

private theorem tuplePats {p ps} (a : PBuild ts .pat i p j)
    (h : Series (Separator ts ",") (PBuild ts .pat) j ps k) (hn : ps ≠ []) :
    Builds grammar ts ["comma_pats"] i [.pats (p::ps)] k :=
  commas (r := PBuild ts .pat) (fun x s y => build 89 (cons x (mark "Comma" s rfl y)) rfl rfl)
    (fun x s y => build 90 (cons x (mark "Comma" s rfl y)) rfl rfl) a h hn

private theorem span {l p} (h : PatternSyntax ts l i p j) : extent ts i j = p.span := extent_eq h.covers

theorem pattern {l p} (hu : ∀ i s, ¬ At ts i (.literal .unit) s) (h : PatternSyntax ts l i p j) :
    Builds grammar ts [patternSymbol l] i [.pat p] j := by
  induction h using PatternSyntax.rec
    (motive_2 := fun i xs j _ => Series (Separator ts ",") (PBuild ts .pat) i xs j)
    (motive_3 := fun i xs j _ => Semis ts (PBuild ts .pat) i xs j)
    (motive_4 := fun i xs j _ => Semis ts (FBuild ts) i xs j)
    (motive_5 := fun i xs j _ => Semis ts (PBuild ts .atom) i xs j)
    (motive_6 := fun i xs j _ => Series Eq (PBuild ts .atom) i xs j)
    (motive_7 := fun i f j _ => FBuild ts i f j) with
  | wild t => exact build 61 (mark "Under" ⟨_,t⟩ rfl .nil) rfl (by rw [span (.wild t)]; rfl)
  | lit t => exact build 70 (lit t (hu _ _)) rfl (by rw [span (.lit t)]; rfl)
  | unit a b => exact build 70 (unit a b) rfl (by rw [span (.unit a b)]; rfl)
  | id p c => exact build 62 (path p) rfl (by rw [extent_eq c]; rfl)
  | add x s n d =>
    have e := span (.add x s n d)
    obtain ⟨_,ht⟩ := n
    exact build 72 (cons (name x) (mark "Plus" s rfl (.shift ht (decimal_tag d) .nil))) rfl (by rw [e]; rfl)
  | paren a p b x =>
    exact build 68 (surround "Lparen" "Rparen" a b x rfl rfl) rfl (by rw [span (.paren a p b)]; rfl)
  | alias a p s f b x =>
    exact build 71 (surround "Lparen" "Rparen" a b (cons x (mark "As" s rfl (name f))) rfl rfl)
      rfl (by rw [span (.alias a p s f b)]; rfl)
  | typed a p s t b x =>
    exact build 63 (surround "Lparen" "Rparen" a b (cons x (mark "Colon" s rfl (types t))) rfl rfl)
      rfl (by rw [span (.typed a p s t b)]; rfl)
  | tuple a p hn ps b x xs =>
    exact build 67 (surround "Lparen" "Rparen" a b (tuplePats x xs hn) rfl rfl)
      rfl (by rw [span (.tuple a p hn ps b)]; rfl)
  | list a ps b xs =>
    exact build 69 (surround "Lsquare" "Rsquare" a b (listPats xs) rfl rfl)
      rfl (by rw [span (.list a ps b)]; rfl)
  | record a hn ps b xs =>
    exact build 64 (surround "LtBar" "BarGt" a b (recPats xs hn) rfl rfl)
      rfl (by rw [span (.record a hn ps b)]; rfl)
  | vector a hn ps b xs =>
    exact build 65 (surround "BraceBar" "BarBrace" a b (vecPats xs hn) rfl rfl)
      rfl (by rw [span (.vector a hn ps b)]; rfl)
  | concat a hn ps b xs =>
    exact build 66 (surround "BraceBar" "BarBrace" a b (atomicTwo xs hn) rfl rfl)
      rfl (by rw [span (.concat a hn ps b)]; rfl)
  | simple _ x => exact build 77 x rfl rfl
  | apply p _ c xs =>
    cases xs with
    | nil =>
      refine build 77 (syms := ["atomic_pat"]) (vs := [.pat _]) ?_ rfl rfl
      exact build 62 (path p) rfl (by rw [extent_eq c]; rfl)
    | cons eq x rest =>
      exact build 78 (cons (path p) (atomic (.cons eq x rest) (by simp))) rfl (by rw [extent_eq c]; rfl)
  | pat _ x => exact build 79 x rfl rfl
  | cons a s b x y =>
    exact build 80 (cons x (mark "ColonColon" s rfl y)) rfl (by rw [span (.cons a s b)]; rfl)
  | field p eq _ x => exact build 91 (cons (path p) (mark "Eq" eq rfl x)) rfl rfl
  | _ =>
    first
    | exact .nil
    | exact .last (by assumption)
    | exact .more (by assumption) (by assumption) (by assumption)
    | apply Series.cons <;> assumption

theorem parameters {ps} (hu : ∀ i s, ¬ At ts i (.literal .unit) s)
    (h : Series Eq (PatternSyntax ts .atom) i ps j) (hn : ps ≠ []) :
    Builds grammar ts ["atomic_pats1"] i [.pats ps] j := by
  induction h with
  | nil => contradiction
  | cons eq p tail ih =>
    cases eq
    cases tail with
    | nil => exact build 197 (pattern hu p) rfl rfl
    | cons => exact build 198 (cons (pattern hu p) (ih (by simp))) rfl rfl

theorem annotation {x} (h : AnnotationSyntax ts i x j) :
    Builds grammar ts ["opt_typ_annot"] i [.annotation x] j := by
  cases h with
  | none => exact build 195 .nil rfl rfl
  | some s t => exact build 196 (mark "Colon" s rfl (types t)) rfl rfl

private theorem head {a} (hu : ∀ i s, ¬ At ts i (.literal .unit) s) (h : HeadSyntax ts false i a j) :
    ∃ p, Builds grammar ts ["pat"] i [.pat p] j ∧ letHead p = a := by
  cases h with
  | value p hn =>
    refine ⟨_,pattern hu p,?_⟩
    unfold letHead
    split <;> first | rfl | exact (hn _ _ _ (by assumption)).elim
  | @function _ _ _ _ f ps x hn xs =>
    have hs : ∀ {i ps j}, Series Eq (PatternSyntax ts .atom) i ps j → Series Eq (PBuild ts .atom) i ps j := by
      intro _ _ _ h
      induction h with
      | nil => exact .nil
      | cons e p _ ih => exact .cons e (pattern hu p) ih
    have id := path (p := ⟨f,[]⟩) ⟨_,x,.nil⟩
    refine ⟨⟨extent ts i j,.app ⟨f,[]⟩ ps⟩,?_,?_⟩
    · refine build 79 (syms := ["app_pat"]) (vs := [.pat _]) ?_ rfl rfl
      exact build 78 (cons id (atomic (hs xs) hn)) rfl rfl
    · cases ps <;> first | contradiction | rfl

theorem binding {a t e l} (hu : ∀ i s, ¬ At ts i (.literal .unit) s)
    (h : HeadSyntax ts false i a j) (ht : AnnotationSyntax ts j t k)
    (eq : SymbolAt ts k "=") (x : Builds grammar ts ["exp"] (k+1) [.expr e] l) :
    Builds grammar ts ["letbind"] i [.binding ⟨a,t,e⟩] l := by
  obtain ⟨_,p,rfl⟩ := head hu h
  exact build 206 (cons p (cons (annotation ht) (mark "Eq" eq rfl x))) rfl rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
