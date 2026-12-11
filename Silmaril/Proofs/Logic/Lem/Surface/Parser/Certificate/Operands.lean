module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Types.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Precedence.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose

/-! # Expression operands, precedence productions and identifier locations -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {ts : Array Token} {i j k : Nat}
set_option maxRecDepth 5000

private theorem operator {syms vs sym act v} (args : Builds grammar ts syms i vs j)
    (h : ((sym,syms),act) ∈ operators) (e : act (extent ts i j) vs = some v) :
    Builds grammar ts [sym] i [v] j := by
  have hm : ((sym,syms),act) ∈ rows := List.mem_flatten.mpr ⟨operators,by simp,h⟩
  obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
  exact build (n+1) args (by simp [rule?,grammar,hn]) (by simp [applyAction,table,hn,e])

abbrev EBuild (ts : Array Token) (sym : String) (i : Nat) (e : Expr) (j : Nat) :=
  Builds grammar ts [sym] i [.expr e] j

abbrev OpBuild (ts : Array Token) :=
  InfixSyntax ts (EBuild ts "app_exp") (EBuild ts "right_atomic_exp")

private theorem derives {p b e} (h : Precedence.Derives Precedence.productions ts
    (EBuild ts "app_exp") (EBuild ts "right_atomic_exp") p b i e j) :
    EBuild ts (tier p b) i e j := by
  induction h with
  | app x | ext x => exact x
  | pass hp _ ih =>
    exact operator ih (act := pass) (List.mem_map.mpr ⟨_,hp,rfl⟩) rfl
  | bin hp atOp he _ _ x y =>
    obtain ⟨_,ht⟩ := atOp
    refine operator (cons x (.shift ht ?_ y)) (act := Parser.Certificate.binary)
      (List.mem_map.mpr ⟨_,hp,rfl⟩) ?_
    · simp [tag,symbolTag,he]
    · simp [Parser.Certificate.binary,he]

theorem full {e} (h : OpBuild ts 1 true i e j) : EBuild ts "exp" i e j := by
  obtain ⟨b,_,hb⟩ := (Precedence.tiers (by decide) (by decide)).mp h
  have hp : .exp b ∈ Precedence.productions := by cases b <;> simp [Precedence.productions]
  exact operator (derives hb) (act := pass) (List.mem_map.mpr ⟨_,hp,rfl⟩) rfl

theorem recordBase {e} (h : OpBuild ts 5 false i e j) : EBuild ts "at_exp" i e j := by
  obtain ⟨b,hn,hb⟩ := (Precedence.tiers (by decide) (by decide)).mp h
  cases b
  · exact derives hb
  · cases hn rfl

private theorem lastStop {xs} (h : Series (Separator ts ".") (NameSyntax ts) j xs k)
    {x} (head : NameSyntax ts i x j) :
    (xs.getLast?.getD x).span.stop = (ts[k-1]?.getD default).span.stop := by
  induction h generalizing i x with
  | nil =>
    simpa [extent,head.covers.1] using (congrArg Span.stop (extent_eq head.covers)).symm
  | @cons _ _ _ _ y ys _ h _ ih =>
    have e := ih h
    cases ys with
    | nil => exact e
    | cons z zs => simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil z zs)] using e

theorem pathReference {p s} (h : PathSyntax ts i p j) (c : Covers ts i j s) :
    (⟨s,.ident p⟩ : Expr) = reference p := by
  obtain ⟨_,x,xs⟩ := h
  have a := congrArg Span.start (extent_eq x.covers)
  simp [extent,x.covers.1] at a
  rw [← extent_eq c]
  simp [reference,extent,c.1,a,lastStop xs x]

theorem tupleExps {x xs} (a : EBuild ts "exp" i x j)
    (h : Series (Separator ts ",") (EBuild ts "exp") j xs k) (hn : xs ≠ []) :
    Builds grammar ts ["comma_exps"] i [.exprs (x::xs)] k :=
  commas (r := EBuild ts "exp") (fun x s y => build 181 (cons x (mark "Comma" s rfl y)) rfl rfl)
    (fun x s y => build 182 (cons x (mark "Comma" s rfl y)) rfl rfl) a h hn

theorem listExps {xs} (h : Semis ts (EBuild ts "exp") i xs j) :
    Builds grammar ts ["semi_exps"] i [.exprs xs] j := by
  cases xs with
  | nil => cases h; exact build 186 .nil rfl rfl
  | cons =>
    refine build 187 (syms := ["semi_exps_help"]) (vs := [.exprs _]) ?_ rfl rfl
    exact semis (fun x => build 183 x rfl rfl) (fun x s => build 184 (cons x (mark "Semi" s rfl .nil)) rfl rfl)
      (fun x s y => build 185 (cons x (mark "Semi" s rfl y)) rfl rfl) h (by simp)

abbrev FExp (ts : Array Token) (i : Nat) (x : Path × Expr) (j : Nat) :=
  Builds grammar ts ["fexp"] i [.fexp x] j

theorem recExps {xs} (h : Semis ts (FExp ts) i xs j) (hn : xs ≠ []) :
    Builds grammar ts ["fexps"] i [.fexps xs] j := by
  refine build 202 (syms := ["fexps_help"]) (vs := [.fexps _]) ?_ rfl rfl
  exact semis (fun x => build 203 x rfl rfl) (fun x s => build 204 (cons x (mark "Semi" s rfl .nil)) rfl rfl)
    (fun x s y => build 205 (cons x (mark "Semi" s rfl y)) rfl rfl) h hn

abbrev Binders (ts : Array Token) (i : Nat) (bs : List (Binder Expr)) (j : Nat) :=
  Builds grammar ts ["quant_bindings"] i [.binders bs] j

abbrev BinderStep (ts : Array Token) (i : Nat) (b : Binder Expr) (j : Nat) :=
  Binders ts i [b] j ∧ ∀ {bs k}, Binders ts j bs k → Binders ts i (b::bs) k

theorem binders {xs} (h : Series Eq (BinderStep ts) i xs j) (hn : xs ≠ []) : Binders ts i xs j := by
  induction h with
  | nil => contradiction
  | cons eq hd tail ih =>
    cases eq
    cases tail with
    | nil => exact hd.1
    | cons => exact hd.2 (ih (by simp))

abbrev Arms (ts : Array Token) (i : Nat) (xs : List (Pattern × Expr)) (j : Nat) :=
  Builds grammar ts ["patexps"] i [.arms xs] j

abbrev ArmStep (ts : Array Token) (i : Nat) (x : Pattern × Expr) (j : Nat) :=
  Arms ts i [x] j ∧ ∀ {xs k}, SymbolAt ts j "|" → Arms ts (j+1) xs k → Arms ts i (x::xs) k

theorem arms {xs} (h : Separated ts "|" (ArmStep ts) i xs j) : Arms ts i xs j :=
  separated (fun x => x.1) (fun x s y => x.2 s y) h

abbrev DoExps (ts : Array Token) (i : Nat) (xs : List (Pattern × Expr)) (j : Nat) :=
  Builds grammar ts ["do_exps"] i [.arms xs] j

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
