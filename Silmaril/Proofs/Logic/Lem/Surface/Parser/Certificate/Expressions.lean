module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Leaves
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Types
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Patterns
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Operands

/-! # Embed expression syntax, including right-extending terms and identifier projections -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {ts : Array Token} {i j : Nat}
set_option maxRecDepth 5000

-- An identifier is a field_exp but never an atomic_exp in parser.mly.
-- Its path consumes dots and rules 119–120 reconstruct its location.
private def Goal (ts : Array Token) (l : ExprLevel) (i : Nat) (x : Expr) (j : Nat) : Prop :=
  match l with
  | .atom => EBuild ts "atomic_exp" i x j ∨
      ∃ p, Builds grammar ts ["id"] i [.path p] j ∧ x = reference p ∧ ¬ SymbolAt ts j "."
  | .field => EBuild ts "field_exp" i x j
  | .app => EBuild ts "app_exp" i x j
  | .right => EBuild ts "right_atomic_exp" i x j
  | .op p b =>
    if p = 1 ∧ b = true then EBuild ts "exp" i x j
    else if p = 5 ∧ b = false then EBuild ts "at_exp" i x j
    else OpBuild ts p b i x j

private structure DoStep (ts : Array Token) (i : Nat) (b : Pattern × Expr) (j : Nat) : Prop where
  prepend {bs k} : DoExps ts j bs k → DoExps ts i (b::bs) k

private theorem span {l x} (h : ExprSyntax ts l i x j) : extent ts i j = x.span := extent_eq h.covers

private theorem expression {l x} (hu : ∀ i s, ¬ At ts i (.literal .unit) s) (h : ExprSyntax ts l i x j) :
    Goal ts l i x j := by
  induction h using ExprSyntax.rec
    (motive_2 := fun i b j _ => BinderStep ts i b j)
    (motive_3 := fun i x j _ => ArmStep ts i x j)
    (motive_4 := fun i xs j _ => Arms ts i xs j ∨ (SymbolAt ts i "|" ∧ Arms ts (i+1) xs j))
    (motive_5 := fun i b j _ => DoStep ts i b j)
    (motive_6 := fun i es j _ => Series (Separator ts ",") (EBuild ts "exp") i es j)
    (motive_7 := fun i es j _ => Semis ts (EBuild ts "exp") i es j)
    (motive_8 := fun i bs j _ => Series Eq (BinderStep ts) i bs j)
    (motive_9 := fun i fs j _ => Semis ts (FExp ts) i fs j)
    (motive_10 := fun i bs j _ => DoExps ts i bs j)
    (motive_11 := fun i b j _ => Builds grammar ts ["letbind"] i [.binding b] j)
    (motive_12 := fun p b i e j _ => OpBuild ts p b i e j)
    (motive_13 := fun i xs j _ => Series (Separator ts "|") (ArmStep ts) i xs j)
    (motive_14 := fun i f j _ => FExp ts i f j) with
  | ident p c hn => exact Or.inr ⟨_,path p,pathReference p c,hn⟩
  | literal t => exact Or.inl (build 103 (lit t (hu _ _)) rfl (by rw [span (.literal t)]; rfl))
  | unit a b => exact Or.inl (build 103 (unit a b) rfl (by rw [span (.unit a b)]; rfl))
  | backend t =>
    have e := span (.backend t)
    obtain ⟨_,ht⟩ := t
    exact Or.inl (build 104 (.shift (sym := "BacktickString") ht rfl .nil) rfl (by rw [e]; rfl))
  | nvar t =>
    have e := span (.nvar t)
    obtain ⟨_,ht⟩ := t
    exact Or.inl (build 105 (.shift (sym := "Nvar") ht rfl .nil) rfl (by rw [e]; rfl))
  | paren a h b x =>
    exact Or.inl (build 101 (surround "Lparen" "Rparen" a b x rfl rfl) rfl (by rw [span (.paren a h b)]; rfl))
  | block a h b x =>
    exact Or.inl (build 102 (surround "Begin_" "End" a b x rfl rfl) rfl (by rw [span (.block a h b)]; rfl))
  | typed a h s t b x =>
    exact Or.inl (build 97 (surround "Lparen" "Rparen" a b (cons x (mark "Colon" s rfl (types t))) rfl rfl)
      rfl (by rw [span (.typed a h s t b)]; rfl))
  | tuple a h hn hs b x xs =>
    exact Or.inl (build 100 (surround "Lparen" "Rparen" a b (tupleExps x xs hn) rfl rfl)
      rfl (by rw [span (.tuple a h hn hs b)]; rfl))
  | vector a h b xs =>
    exact Or.inl (build 98 (surround "BraceBar" "BarBrace" a b (listExps xs) rfl rfl)
      rfl (by rw [span (.vector a h b)]; rfl))
  | @collection flag _ _ _ _ _ a h b xs =>
    have e := span (.collection a h b)
    cases flag
    · exact Or.inl (build 108 (surround "Lcurly" "Rcurly" a b (listExps xs) rfl rfl) rfl (by rw [e]; rfl))
    · exact Or.inl (build 99 (surround "Lsquare" "Rsquare" a b (listExps xs) rfl rfl) rfl (by rw [e]; rfl))
  | setComp a hx s hy b x y =>
    exact Or.inl (build 106 (surround "Lcurly" "Rcurly" a b (cons x (mark "Bar" s rfl y)) rfl rfl)
      rfl (by rw [span (.setComp a hx s hy b)]; rfl))
  | @comp flag _ _ _ _ _ _ _ _ _ a hx c f hn hs d hy b x bs y =>
    have e := span (.comp a hx c f hn hs d hy b)
    have mid := cons x (mark "Bar" c rfl (mark "Forall" f rfl (cons (binders bs hn) (mark "Bar" d rfl y))))
    cases flag
    · exact Or.inl (build 107 (surround "Lcurly" "Rcurly" a b mid rfl rfl) rfl (by rw [e]; rfl))
    · exact Or.inl (build 109 (surround "Lsquare" "Rsquare" a b mid rfl rfl) rfl (by rw [e]; rfl))
  | record a hn h b xs =>
    exact Or.inl (build 95 (surround "LtBar" "BarGt" a b (recExps xs hn) rfl rfl)
      rfl (by rw [span (.record a hn h b)]; rfl))
  | update a h w hn hs b x xs =>
    exact Or.inl (build 96 (surround "LtBar" "BarGt" a b (cons x (mark "With" w rfl (recExps xs hn))) rfl rfl)
      rfl (by rw [span (.update a h w hn hs b)]; rfl))
  | cases a h w hs b x xs =>
    have e := span (.cases a h w hs b)
    rcases xs with xs | ⟨s,xs⟩
    · exact Or.inl (build 112 (surround "Match" "End" a b (cons x (mark "With" w rfl xs)) rfl rfl)
        rfl (by rw [e]; rfl))
    · exact Or.inl (build 113 (surround "Match" "End" a b (cons x (mark "With" w rfl (mark "Bar" s rfl xs)))
        rfl rfl) rfl (by rw [e]; rfl))
  | function a h b xs =>
    have e := span (.function a h b)
    rcases xs with xs | ⟨s,xs⟩
    · exact Or.inl (build 110 (surround "Function_" "End" a b xs rfl rfl) rfl (by rw [e]; rfl))
    · exact Or.inl (build 111 (surround "Function_" "End" a b (mark "Bar" s rfl xs) rfl rfl)
        rfl (by rw [e]; rfl))
  | doBlock a m hb s h b bs x =>
    exact Or.inl (build 114 (surround "Do" "End" a b (cons (path m) (cons bs (mark "In" s rfl x))) rfl rfl)
      rfl (by rw [span (.doBlock a m hb s h b)]; rfl))
  | field h a =>
    rcases a with x | ⟨p,x,rfl,_⟩
    · exact build 115 x rfl rfl
    · exact build 121 x rfl (by rw [span h]; rfl)
  | select _ s p c a =>
    rcases a with x | ⟨_,_,_,hn⟩
    · exact build 116 (cons x (mark "Dot" s rfl (path p))) rfl (by rw [extent_eq c]; rfl)
    · exact (hn s).elim
  | index h s n b a =>
    have e := span (.index h s n b)
    have tail := mark "DotBrace" s rfl (cons (length n) (mark "Rsquare" ⟨_,b⟩ rfl .nil))
    rcases a with x | ⟨_,x,rfl,_⟩
    · exact build 117 (cons x tail) rfl (by rw [e]; rfl)
    · exact build 119 (cons x tail) rfl (by rw [e]; rfl)
  | slice h s m c d n b a =>
    have e := span (.slice h s m c d n b)
    have tail := mark "DotBrace" s rfl (cons (length m) (mark "Dot" c rfl (mark "Dot" d rfl
      (cons (length n) (mark "Rsquare" ⟨_,b⟩ rfl .nil)))))
    rcases a with x | ⟨_,x,rfl,_⟩
    · exact build 118 (cons x tail) rfl (by rw [e]; rfl)
    · exact build 120 (cons x tail) rfl (by rw [e]; rfl)
  | app _ x => exact build 122 x rfl rfl
  | apply a b x y => exact build 123 (cons x y) rfl (by rw [span (.apply a b)]; rfl)
  | ite a h t hy b hz x y z =>
    exact build 126 (mark "If_" ⟨_,a⟩ rfl (cons x (mark "Then" t rfl (cons y (mark "Else" b rfl z)))))
      rfl (by rw [span (.ite a h t hy b hz)]; rfl)
  | @lambda _ _ _ _ ps v a hn hs s h x =>
    have mid := build (sym := "patsexp") (v := .lambda ps v) 194
      (cons (parameters hu hs hn) (mark "Arrow" s rfl x)) rfl rfl
    exact build 127 (mark "Fun_" ⟨_,a⟩ rfl mid) rfl (by rw [span (.lambda a hn hs s h)]; rfl)
  | @quant flag _ _ _ _ _ _ a hn hs d h bs x =>
    have e := span (.quant a hn hs d h)
    have mid := cons (binders bs hn) (mark "Dot" d rfl x)
    cases flag
    · exact build 125 (mark "Exists" ⟨_,a⟩ rfl mid) rfl (by rw [e]; rfl)
    · exact build 124 (mark "Forall" ⟨_,a⟩ rfl mid) rfl (by rw [e]; rfl)
  | letIn a hb s h b x =>
    exact build 128 (mark "Let_" ⟨_,a⟩ rfl (cons b (mark "In" s rfl x)))
      rfl (by rw [span (.letIn a hb s h)]; rfl)
  | op _ ih =>
    simp only [Goal]
    split
    · rename_i e
      obtain ⟨rfl,rfl⟩ := e
      exact full ih
    · split
      · rename_i e
        obtain ⟨rfl,rfl⟩ := e
        exact recordBase ih
      · exact ih
  | name x => exact ⟨build 188 (name x) rfl rfl,fun bs => build 191 (cons (name x) bs) rfl rfl⟩
  | @domain flag _ _ _ _ _ l p s _ r x =>
    have tail := cons x (mark "Rparen" r rfl .nil)
    cases flag
    · have head := mark "Lparen" l rfl (cons (pattern hu p) (mark "MEM" s rfl tail))
      exact ⟨build 190 head rfl rfl,fun bs => build 193 (append head bs) rfl rfl⟩
    · have head := mark "Lparen" l rfl (cons (pattern hu p) (mark "IN" s rfl tail))
      exact ⟨build 189 head rfl rfl,fun bs => build 192 (append head bs) rfl rfl⟩
  | arm p a _ x =>
    have head := cons (pattern hu p) (mark "Arrow" a rfl x)
    exact ⟨build 199 head rfl rfl,fun b xs => build 200 (append head (mark "Bar" b rfl xs)) rfl rfl⟩
  | arms sep _ _ a xs =>
    have all := arms ⟨_,_,_,rfl,a,xs⟩
    rcases sep with rfl | ⟨s,rfl⟩
    · exact .inl all
    · exact .inr ⟨s,all⟩
  | bind p a _ s x =>
    constructor
    intro _ _ bs
    exact build 208 (cons (pattern hu p) (mark "LeftArrow" a rfl (cons x (mark "Semi" s rfl bs)))) rfl rfl
  | _ =>
    intros
    first
    | exact .nil
    | apply Series.cons <;> assumption
    | apply Semis.last; assumption
    | apply Semis.more <;> assumption
    | exact build 207 .nil rfl rfl
    | rename_i eq _ _ step tail
      cases eq
      exact step.prepend tail
    | rename_i h t s _ x
      exact binding hu h t s x
    | apply InfixSyntax.app; assumption
    | apply InfixSyntax.ext; assumption
    | rename_i h hp _ _ x y
      exact .bin h hp x y
    | rename_i p s _ x
      exact build 201 (cons (path p) (mark "Eq" s rfl x)) rfl rfl

theorem expr {x} (hu : ∀ i s, ¬ At ts i (.literal .unit) s) (h : ExprSyntax ts .full i x j) :
    Builds grammar ts ["exp"] i [.expr x] j := expression hu h

theorem fieldExpr {x} (hu : ∀ i s, ¬ At ts i (.literal .unit) s) (h : ExprSyntax ts .field i x j) :
    Builds grammar ts ["field_exp"] i [.expr x] j := expression hu h

theorem exprs {xs} (hu : ∀ i s, ¬ At ts i (.literal .unit) s) (h : Series Eq (ExprSyntax ts .field) i xs j) :
    Builds grammar ts ["exps"] i [.exprs xs] j := by
  induction h with
  | nil => exact build 215 .nil rfl rfl
  | cons eq a _ b => cases eq; exact build 216 (cons (fieldExpr hu a) b) rfl rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
