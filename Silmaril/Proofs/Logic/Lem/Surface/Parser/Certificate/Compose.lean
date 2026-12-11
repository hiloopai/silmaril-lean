module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Precedence.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Source.Thms

/-! # Composition at source names, declaration boundaries and modules -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {g : Array Production} {ts : Array Token} {syms : List String}
  {i j k l : Nat} {vs : List Value} {s : Span}

theorem append {ys us} (hx : Builds g ts syms i vs j) (hy : Builds g ts ys j us k) :
    Builds g ts (syms ++ ys) i (vs ++ us) k := by
  induction hx with
  | nil => exact hy
  | shift ht hs _ ih => exact .shift ht hs (ih hy)
  | reduce hp args ha _ _ ih => exact .reduce hp args ha (ih hy)

theorem cons {sym v} (h : Builds g ts [sym] i [v] j) (hs : Builds g ts syms j vs k) :
    Builds g ts (sym :: syms) i (v :: vs) k := append h hs

theorem build (n : Nat) {sym v} (args : Builds grammar ts syms i vs j)
    (h : rule? grammar n = some (sym,syms))
    (ha : applyAction n (extent ts i j) vs = some v) : Builds grammar ts [sym] i [v] j :=
  .reduce h args ha .nil

theorem mark (sym : String) {word syms vs} (h : SymbolAt ts i word)
    (e : tag (.sym word) = some sym) (rest : Builds grammar ts syms (i+1) vs j) :
    Builds grammar ts (sym :: syms) i (.tok (ts[i]?.getD default) :: vs) j := by
  obtain ⟨_,_,ht⟩ := h
  rw [ht]
  exact .shift ht e rest

theorem surround (left right : String) {l r : String} {a b}
    (hl : At ts i (.sym l) a) (hr : At ts j (.sym r) b)
    (x : Builds grammar ts syms (i+1) vs j) (h : tag (.sym l) = some left) (e : tag (.sym r) = some right) :
    Builds grammar ts (left :: syms ++ [right]) i
      (.tok (ts[i]?.getD default) :: vs ++ [.tok (ts[j]?.getD default)]) (j+1) :=
  mark left ⟨_,hl⟩ h (append x (mark right ⟨_,hr⟩ e .nil))

/-- Induct from the last element of a nonempty, right-recursive list. -/
theorem separated {α} {r : Nat → α → Nat → Prop} {op}
    {sym : String} {val : List α → Value}
    (one : ∀ {i x j}, r i x j → Builds grammar ts [sym] i [val [x]] j)
    (more : ∀ {i x j xs k}, r i x j → SymbolAt ts j op →
      Builds grammar ts [sym] (j+1) [val xs] k → Builds grammar ts [sym] i [val (x::xs)] k)
    {xs} (h : Separated ts op r i xs j) : Builds grammar ts [sym] i [val xs] j := by
  obtain ⟨x,ys,k,rfl,a,b⟩ := h
  induction b generalizing i x with
  | nil => exact one a
  | cons sep hd _ ih =>
    obtain ⟨s,rfl⟩ := sep
    exact more a s (ih _ hd)

/-- Nonempty semicolon lists may have one final separator. -/
theorem semis {α} {r : Nat → α → Nat → Prop} {sym : String} {val : List α → Value}
    (one : ∀ {i x j}, r i x j → Builds grammar ts [sym] i [val [x]] j)
    (last : ∀ {i x j}, r i x j → SymbolAt ts j ";" → Builds grammar ts [sym] i [val [x]] (j+1))
    (more : ∀ {i x j xs k}, r i x j → SymbolAt ts j ";" →
      Builds grammar ts [sym] (j+1) [val xs] k → Builds grammar ts [sym] i [val (x::xs)] k)
    {xs} (h : Semis ts r i xs j) (hn : xs ≠ []) : Builds grammar ts [sym] i [val xs] j := by
  induction h with
  | nil => contradiction
  | last a => exact one a
  | @more _ _ _ _ xs a s tail ih =>
    cases xs with
    | nil => cases tail; exact last a s
    | cons => exact more a s (ih (by simp))

/-- Tuple lists have at least two operands. -/
theorem commas {α} {r : Nat → α → Nat → Prop} {sym : String} {val : List α → Value}
    (two : ∀ {i x j y k}, r i x j → SymbolAt ts j "," → r (j+1) y k →
      Builds grammar ts [sym] i [val [x,y]] k)
    (more : ∀ {i x j xs k}, r i x j → SymbolAt ts j "," →
      Builds grammar ts [sym] (j+1) [val xs] k → Builds grammar ts [sym] i [val (x::xs)] k)
    {x xs} (head : r i x j) (h : Series (Separator ts ",") r j xs k) (hn : xs ≠ []) :
    Builds grammar ts [sym] i [val (x::xs)] k := by
  induction h generalizing i x with
  | nil => contradiction
  | cons sep y tail ih =>
    obtain ⟨s,rfl⟩ := sep
    cases tail with
    | nil => exact two head s y
    | cons => exact more head s (ih y (by simp))

theorem extent_eq (h : Covers ts i j s) : extent ts i j = s := by
  obtain ⟨lt,_,_,_,_,⟨_,ha⟩,⟨_,hb⟩,_,_,rfl⟩ := h
  simp [extent,lt,ha,hb]

set_option maxRecDepth 5000

private def number : Precedence.Terminal → Nat
  | .Eq => 2 | .IN => 3 | .MEM => 4 | .MinusMinusGt => 5 | .AmpAmp => 6
  | .BarBar => 7 | .ColonColon => 8 | .Star => 9 | .Plus => 10 | .GtEq => 11
  | .PlusX => 12 | .StarX => 13 | .GtEqX => 14 | .EqualX => 15
  | .StarstarX => 16 | .At => 17 | .AtX => 18

private theorem prefix_rules (t : Precedence.Terminal) :
    rule? grammar (number t) = some ("x", ["Lparen",operatorTag t,"Rparen"]) ∧
    applyAction (number t) = prefixName := by
  cases t <;> exact ⟨rfl,rfl⟩

theorem name {x} (h : NameSyntax ts i x j) : Builds grammar ts ["x"] i [.name x] j := by
  have e := extent_eq h.covers
  cases h with
  | plain h =>
    obtain ⟨_,ht⟩ := h
    exact build 1 (.shift (sym := "X") ht rfl .nil) rfl rfl
  | @infixName a b c op _ _ hh ht hr hi hs =>
    obtain ⟨_,hl⟩ := hh
    obtain ⟨⟨p,d⟩,hp⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨t,ht'⟩ := Precedence.exists_terminal (op := ⟨b,op⟩) hp
    have hc : tag (.sym op) = some (operatorTag t) := by simp [tag,symbolTag,ht']
    obtain ⟨shape,act⟩ := prefix_rules t
    refine build (number t) (.shift hl rfl (.shift ht hc (.shift hr rfl .nil))) shape ?_
    rw [act,e]
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl,hstar⟩
    · rfl
    · simp [prefixName,hstar]

private theorem pathTail {xs} (h : Series (Separator ts ".") (NameSyntax ts) j xs k)
    {x} (head : NameSyntax ts i x j) :
    Builds grammar ts ["id_help"] i [.path ⟨x,xs⟩] k := by
  induction h generalizing x i with
  | nil => exact build 20 (name head) rfl rfl
  | cons sep y _ ih =>
    obtain ⟨⟨_,_,ht⟩,rfl⟩ := sep
    exact build 21 (cons (name head) (.shift (sym := "Dot") ht rfl (ih y))) rfl rfl

theorem path {p} (h : PathSyntax ts i p j) : Builds grammar ts ["id"] i [.path p] j := by
  obtain ⟨_,head,tail⟩ := h
  exact build 19 (pathTail tail head) rfl rfl

variable {ds : List Decl}

private theorem sequence (h : Series Eq (Item ts) i ds j) (hn : ds ≠ []) :
    Builds grammar ts ["defs_help"] i [.decls ds] j := by
  induction h with
  | nil => contradiction
  | @cons i m k j d ds eq hd hs ih =>
    subst m
    obtain ⟨z,hz,_,sep⟩ := hd
    cases ds with
    | nil =>
      cases hs
      rcases sep with rfl | ⟨⟨_,_,ht⟩,rfl⟩
      · exact build 371 hz rfl rfl
      · exact build 372 (cons hz (.shift (sym := "SemiSemi") ht rfl .nil)) rfl rfl
    | cons a as =>
      have tail := ih (by simp)
      rcases sep with rfl | ⟨⟨_,_,ht⟩,rfl⟩
      · exact build 373 (cons hz tail) rfl rfl
      · exact build 374 (cons hz (.shift (sym := "SemiSemi") ht rfl tail)) rfl rfl

theorem defs (h : Series Eq (Item ts) i ds j) (hn : ds ≠ []) :
    Builds grammar ts ["defs"] i [.decls ds] j :=
  build 375 (sequence h hn) rfl rfl

theorem file (h : Series Eq (Item ts) i ds j) (hn : ds ≠ []) (he : At ts j .eof s) :
    Builds grammar ts ["file"] i [.decls ds] (j+1) := by
  obtain ⟨_,ht⟩ := he
  exact build 376 (cons (defs h hn) (.shift (sym := "Eof") ht rfl .nil)) rfl rfl

theorem body {x} (hm : SymbolAt ts i "module") (hx : NameSyntax ts (i+1) x j)
    (hc : x.val.toList.head?.any Char.isUpper = true) (he : SymbolAt ts j "=")
    (hs : SymbolAt ts (j+1) "struct") (hn : ds ≠ []) (items : Series Eq (Item ts) (j+2) ds k)
    (hf : SymbolAt ts k "end") (hr : DeclRange ts i (k+1) l s) :
    Item ts i ⟨s,.moduleDef x ds⟩ l := by
  obtain ⟨_,_,ha⟩ := hm
  obtain ⟨_,_,hb⟩ := he
  obtain ⟨_,_,hd⟩ := hs
  obtain ⟨_,_,hz⟩ := hf
  refine ⟨_,?_,hr⟩
  refine build 324 (.shift (sym := "Module_") ha rfl (cons (name hx)
    (.shift (sym := "Eq") hb rfl (.shift (sym := "Struct") hd rfl
      (cons (defs items hn) (.shift (sym := "End") hz rfl .nil)))))) rfl ?_
  rw [extent_eq hr.1, show applyAction 324 = moduleDef from rfl]
  simp [moduleDef,hc]

theorem alias {x p} (hm : SymbolAt ts i "module") (hx : NameSyntax ts (i+1) x j)
    (hc : x.val.toList.head?.any Char.isUpper = true) (he : SymbolAt ts j "=")
    (hp : PathSyntax ts (j+1) p k) (hr : DeclRange ts i k l s) :
    Item ts i ⟨s,.moduleAlias x p⟩ l := by
  obtain ⟨_,_,ha⟩ := hm
  obtain ⟨_,_,hb⟩ := he
  refine ⟨_,?_,hr⟩
  refine build 325 (.shift (sym := "Module_") ha rfl (cons (name hx)
    (.shift (sym := "Eq") hb rfl (path hp)))) rfl ?_
  rw [extent_eq hr.1, show applyAction 325 = moduleAlias from rfl]
  simp [moduleAlias,hc]

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
