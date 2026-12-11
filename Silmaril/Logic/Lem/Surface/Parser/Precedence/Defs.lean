module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Defs

/-! # The two families of infix productions in Lem's parser.mly

At each level there are two nonterminals. The ordinary one ends in an
application. The other ends in a bare conditional, lambda, let or quantifier.
The Boolean index records *which* nonterminal was derived.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser.Precedence
open Lexer

/-- The terminal names of the pinned ocamlyacc grammar. -/
inductive Terminal where
  | StarstarX | Star | StarX | Plus | PlusX | ColonColon | At | AtX
  | Eq | EqualX | GtEq | GtEqX | IN | MEM | AmpAmp | BarBar | MinusMinusGt
  deriving DecidableEq, Repr

/-- Recover the terminal from the spelling of a *symbol* token.
Escaped identifiers are name tokens even if their payload is an operator. -/
def terminal? (s : String) : Option Terminal :=
  match s with
  | "|" | "->" | "<-" | "=>" | "==>" | "<|" | "|>" | "|]" => none
  | "-->" => some .MinusMinusGt
  | "||" => some .BarBar
  | "&&" => some .AmpAmp
  | "IN" => some .IN
  | "MEM" => some .MEM
  | "subset" | "\\" | "NIN" => some .EqualX
  | "::" => some .ColonColon
  | "union" => some .PlusX
  | "inter" | "mod" | "div" | "land" | "lor" | "lxor" => some .StarX
  | "lsl" | "lsr" | "asr" => some .StarstarX
  | _ =>
    match s.toList with
    | '*' :: '*' :: _ => some .StarstarX
    | '*' :: _ | '/' :: _ | '%' :: _ => some (if s = "*" then .Star else .StarX)
    | '+' :: _ | '-' :: _ => some (if s = "+" then .Plus else .PlusX)
    | '@' :: _ | '^' :: _ => some (if s = "@" then .At else .AtX)
    | '=' :: _ | '<' :: _ | '>' :: _ | '|' :: _ | '&' :: _ | '$' :: _ =>
      some (if s = "=" then .Eq else if s = ">=" then .GtEq
        else if decide (['>', '='] <+: s.toList) then .GtEqX else .EqualX)
    | _ => none

structure Operands where
  level : Nat
  left : Nat
  right : Nat
  extending : Bool

/-- The left operand is always ordinary. Whenever there is a second
production, it changes the nonterminals of both the result and right operand. -/
def Terminal.operands : Terminal → Operands
  | .StarstarX => ⟨9, 10, 9, true⟩
  | .Star | .StarX => ⟨8, 8, 9, true⟩
  | .Plus | .PlusX => ⟨7, 7, 8, true⟩
  | .ColonColon => ⟨6, 7, 6, true⟩
  | .At | .AtX => ⟨5, 6, 5, true⟩
  | .Eq | .EqualX | .IN | .MEM => ⟨4, 4, 5, true⟩
  | .GtEq | .GtEqX => ⟨4, 4, 5, false⟩
  | .AmpAmp => ⟨3, 4, 3, true⟩
  | .BarBar => ⟨2, 3, 2, true⟩
  | .MinusMinusGt => ⟨1, 2, 1, true⟩

def Terminal.all : List Terminal :=
  [.StarstarX, .Star, .StarX, .Plus, .PlusX, .ColonColon, .At, .AtX,
   .Eq, .EqualX, .GtEq, .GtEqX, .IN, .MEM, .AmpAmp, .BarBar, .MinusMinusGt]

/-- A pass uses the next tighter level. A binary production explicitly
names both operand levels. The two entries for exp use level 1. -/
inductive Production where
  | pass (level : Nat) (ext : Bool)
  | bin (level : Nat) (ext : Bool) (left : Nat) (token : Terminal) (right : Nat)
  | exp (ext : Bool)
  deriving DecidableEq, Repr

def alternatives (p : Nat) (e : Bool) : List Production :=
  .pass p e :: (Terminal.all.filter fun t =>
    t.operands.level == p && (!e || t.operands.extending)).map fun t =>
      .bin p e t.operands.left t t.operands.right

/-- Source productions 129–180 in order. The replay checks this list
against the output of ocamlyacc in the Lean kernel. -/
def productions : List Production :=
  ([9,8,7,6,5,4,3,2,1].flatMap fun p => alternatives p false ++ alternatives p true)
    ++ [.exp true, .exp false]

/-- Of the binary productions only ColonColon constructs Cons. -/
def Terminal.build (t : Terminal) (op : Name) (x y : Expr) : Expr :=
  join (fun a b => if t = .ColonColon then .cons a b else .binop a op b) x y

/-- Derivation using a supplied grammar. There is no minimum binding power
or associativity test. Level 10 stands for app_exp and right_atomic_exp. -/
inductive Derives (g : List Production) (ts : Array Token)
    (app ext : Nat → Expr → Nat → Prop) : Nat → Bool → Nat → Expr → Nat → Prop where
  | app {i x j} : app i x j → Derives g ts app ext 10 false i x j
  | ext {i x j} : ext i x j → Derives g ts app ext 10 true i x j
  | pass {p e i x j} : .pass p e ∈ g → Derives g ts app ext (p+1) e i x j →
      Derives g ts app ext p e i x j
  | bin {p e a t b i x j op y k} : .bin p e a t b ∈ g →
      At ts j (.sym op.val) op.span → terminal? op.val = some t →
      Derives g ts app ext a false i x j → Derives g ts app ext b e (j+1) y k →
      Derives g ts app ext p e i (t.build op x y) k

def Expression (g : List Production) (ts : Array Token) (i : Nat) (x : Expr) (j : Nat) : Prop :=
  ∃ e, .exp e ∈ g ∧ Derives g ts (ExprSyntax ts .app) (ExprSyntax ts .right) 1 e i x j

end Silmaril.Logic.Lem.Surface.Parser.Precedence
