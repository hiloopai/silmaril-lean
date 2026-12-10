module

public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Defs

/-! # Located Lem expressions and infix precedence -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-- Located operator with its source precedence and associativity. -/
def OperatorAt (ts : Array Token) (i : Nat) (op : Name) (power : Nat) (right : Bool) : Prop :=
  At ts i (.sym op.val) op.span ∧ infixInfo op.val = some (power,right)

/-- No operator at this boundary binds at the indicated precedence or higher. -/
def InfixStop (ts : Array Token) (i prec : Nat) : Prop :=
  ∀ op w r, OperatorAt ts i op w r → w < prec

def binary (op : Name) (x y : Expr) : Expr :=
  join (fun a b => if op.val == "::" then .cons a b else .binop a op b) x y

/-- A binary tree with two kinds of leaves. The left operand never extends
to the right. Only the associative side permits another operator of equal
precedence. The >= family excludes right-extending expressions. -/
inductive InfixSyntax (ts : Array Token) (app ext : Nat → Expr → Nat → Prop) :
    Nat → Bool → Nat → Expr → Nat → Prop where
  | app {p r i x j} : app i x j → InfixSyntax ts app ext p r i x j
  | ext {p i x j} : ext i x j → InfixSyntax ts app ext p true i x j
  | bin {p r i j k op w right x y} : OperatorAt ts j op w right → p ≤ w →
      InfixSyntax ts app ext (if right then w+1 else w) false i x j →
      InfixSyntax ts app ext (if right then w else w+1) (r && !op.val.startsWith ">=") (j+1) y k →
      InfixSyntax ts app ext p r i (binary op x y) k

inductive ExprLevel where
  | atom | field | app | right | op (prec : Nat) (allowRight : Bool)

abbrev ExprLevel.full : ExprLevel := .op 1 true

mutual

/-- Fields attach to a single atom before application. An identifier's
dots belong to its path. Applications associate to the left. Infix
trees end in an application or a right-extending expression. -/
inductive ExprSyntax (ts : Array Token) : ExprLevel → Nat → Expr → Nat → Prop where
  | ident {i j id s} : PathSyntax ts i id j → Covers ts i j s → ¬ SymbolAt ts j "." →
      ExprSyntax ts .atom i ⟨s,.ident id⟩ j
  | literal {i v s} : At ts i (.literal v) s → ExprSyntax ts .atom i ⟨s,.lit v⟩ (i+1)
  | backend {i v s} : At ts i (.backend v) s → ExprSyntax ts .atom i ⟨s,.backend v⟩ (i+1)
  | nvar {i v s} : At ts i (.nvar v) s → ExprSyntax ts .atom i ⟨s,.lengthVar v⟩ (i+1)
  | unit {i a b} : At ts i (.sym "(") a → At ts (i+1) (.sym ")") b →
      ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.lit .unit⟩ (i+2)
  | paren {i j a b e} : At ts i (.sym "(") a → ExprSyntax ts .full (i+1) e j →
      At ts j (.sym ")") b → ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.paren e⟩ (j+1)
  | block {i j a b e} : At ts i (.sym "begin") a → ExprSyntax ts .full (i+1) e j →
      At ts j (.sym "end") b → ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.block e⟩ (j+1)
  | typed {i j k a b e t} : At ts i (.sym "(") a → ExprSyntax ts .full (i+1) e j →
      SymbolAt ts j ":" → TypeSyntax ts .ty (j+1) t k → At ts k (.sym ")") b →
      ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.typed e t⟩ (k+1)
  | tuple {i j k a b e es} : At ts i (.sym "(") a → ExprSyntax ts .full (i+1) e j →
      es ≠ [] → Series (Separator ts ",") (ExprSyntax ts .full) j es k → At ts k (.sym ")") b →
      ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.tuple (e::es)⟩ (k+1)
  | vector {i j a b es} : At ts i (.sym "[|") a → Semis ts (ExprSyntax ts .full) (i+1) es j →
      At ts j (.sym "|]") b → ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.vector es⟩ (j+1)
  | collection {isList : Bool} {i j a b es} : At ts i (.sym (if isList then "[" else "{")) a →
      Semis ts (ExprSyntax ts .full) (i+1) es j → At ts j (.sym (if isList then "]" else "}")) b →
      ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩, (if isList then ExprNode.list else .set) es⟩ (j+1)
  | setComp {i j k a b e f} : At ts i (.sym "{") a → ExprSyntax ts .full (i+1) e j →
      SymbolAt ts j "|" → ExprSyntax ts .full (j+1) f k → At ts k (.sym "}") b →
      ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.comprehension false e [] f⟩ (k+1)
  | comp {isList : Bool} {i j k l a b e bs f} : At ts i (.sym (if isList then "[" else "{")) a →
      ExprSyntax ts .full (i+1) e j → SymbolAt ts j "|" → SymbolAt ts (j+1) "forall" →
      bs ≠ [] → Series Eq (QuantBinder ts) (j+2) bs k → SymbolAt ts k "|" →
      ExprSyntax ts .full (k+1) f l → At ts l (.sym (if isList then "]" else "}")) b →
      ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.comprehension isList e bs f⟩ (l+1)
  | record {i j a b fs} : At ts i (.sym "<|") a → fs ≠ [] → Semis ts (Assignment ts (ExprSyntax ts .full)) (i+1) fs j →
      At ts j (.sym "|>") b → ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.record none fs⟩ (j+1)
  | update {i j k a b e fs} : At ts i (.sym "<|") a → ExprSyntax ts (.op 5 false) (i+1) e j →
      SymbolAt ts j "with" → fs ≠ [] → Semis ts (Assignment ts (ExprSyntax ts .full)) (j+1) fs k → At ts k (.sym "|>") b →
      ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.record (some e) fs⟩ (k+1)
  | cases {i j k a b e arms} : At ts i (.sym "match") a → ExprSyntax ts .full (i+1) e j →
      SymbolAt ts j "with" → Branches ts (j+1) arms k → At ts k (.sym "end") b →
      ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.cases (some e) arms⟩ (k+1)
  | function {i j a b arms} : At ts i (.sym "function") a → Branches ts (i+1) arms j →
      At ts j (.sym "end") b → ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.cases none arms⟩ (j+1)
  | doBlock {i j k l a b m bs e} : At ts i (.sym "do") a → PathSyntax ts (i+1) m j →
      Series Eq (DoBind ts) j bs k → SymbolAt ts k "in" → ExprSyntax ts .full (k+1) e l →
      At ts l (.sym "end") b → ExprSyntax ts .atom i ⟨⟨a.start,b.stop⟩,.doBlock m bs e⟩ (l+1)
  | field {i j e} : ExprSyntax ts .atom i e j → ExprSyntax ts .field i e j
  | select {i j k s e id} : ExprSyntax ts .atom i e j → SymbolAt ts j "." →
      PathSyntax ts (j+1) id k → Covers ts i k s → ExprSyntax ts .field i ⟨s,.field e id⟩ k
  | index {i j k b e n} : ExprSyntax ts .atom i e j → SymbolAt ts j ".[" →
      LengthSyntax (At ts) .sum (j+1) n k → At ts k (.sym "]") b →
      ExprSyntax ts .field i ⟨⟨e.span.start,b.stop⟩,.access e n none⟩ (k+1)
  | slice {i j k l b e m n} : ExprSyntax ts .atom i e j → SymbolAt ts j ".[" →
      LengthSyntax (At ts) .sum (j+1) m k → SymbolAt ts k "." → SymbolAt ts (k+1) "." →
      LengthSyntax (At ts) .sum (k+2) n l → At ts l (.sym "]") b →
      ExprSyntax ts .field i ⟨⟨e.span.start,b.stop⟩,.access e m (some n)⟩ (l+1)
  | app {i j e} : ExprSyntax ts .field i e j → ExprSyntax ts .app i e j
  | apply {i j k f x} : ExprSyntax ts .app i f j → ExprSyntax ts .field j x k →
      ExprSyntax ts .app i (join ExprNode.app f x) k
  | ite {i j k l a c t e} : At ts i (.sym "if") a → ExprSyntax ts .full (i+1) c j →
      SymbolAt ts j "then" → ExprSyntax ts .full (j+1) t k → SymbolAt ts k "else" →
      ExprSyntax ts .full (k+1) e l → ExprSyntax ts .right i ⟨⟨a.start,e.span.stop⟩,.ite c t e⟩ l
  | lambda {i j k a ps e} : At ts i (.sym "fun") a → ps ≠ [] →
      Series Eq (PatternSyntax ts .atom) (i+1) ps j → SymbolAt ts j "->" →
      ExprSyntax ts .full (j+1) e k → ExprSyntax ts .right i ⟨⟨a.start,e.span.stop⟩,.lambda ps e⟩ k
  | quant {all : Bool} {i j k a bs e} : At ts i (.sym (if all then "forall" else "exists")) a →
      bs ≠ [] → Series Eq (QuantBinder ts) (i+1) bs j → SymbolAt ts j "." →
      ExprSyntax ts .full (j+1) e k → ExprSyntax ts .right i ⟨⟨a.start,e.span.stop⟩,.quant all bs e⟩ k
  | letIn {i j k a b e} : At ts i (.sym "let") a → BindingSyntax ts (ExprSyntax ts .full) false (i+1) b j →
      SymbolAt ts j "in" → ExprSyntax ts .full (j+1) e k →
      ExprSyntax ts .right i ⟨⟨a.start,e.span.stop⟩,.letIn b e⟩ k
  | op {p r i x j} : InfixSyntax ts (ExprSyntax ts .app) (ExprSyntax ts .right) p r i x j →
      ExprSyntax ts (.op p r) i x j

inductive QuantBinder (ts : Array Token) : Nat → Binder Expr → Nat → Prop where
  | name {i j x} : NameSyntax ts i x j → QuantBinder ts i (.name x) j
  | domain {set : Bool} {i j k p e} : SymbolAt ts i "(" → PatternSyntax ts .pat (i+1) p j →
      SymbolAt ts j (if set then "IN" else "MEM") → ExprSyntax ts .full (j+1) e k →
      SymbolAt ts k ")" → QuantBinder ts i (if set then .set p e else .list p e) (k+1)

inductive Branch (ts : Array Token) : Nat → Pattern × Expr → Nat → Prop where
  | arm {i j k p e} : PatternSyntax ts .pat i p j → SymbolAt ts j "->" →
      ExprSyntax ts .full (j+1) e k → Branch ts i (p,e) k

inductive Branches (ts : Array Token) : Nat → List (Pattern × Expr) → Nat → Prop where
  | arms {i j k l x xs} : (i = j ∨ Separator ts "|" i j) → Branch ts j x k →
      Series (Separator ts "|") (Branch ts) k xs l → Branches ts i (x::xs) l

inductive DoBind (ts : Array Token) : Nat → Pattern × Expr → Nat → Prop where
  | bind {i j k p e} : PatternSyntax ts .pat i p j → SymbolAt ts j "<-" →
      ExprSyntax ts .full (j+1) e k → SymbolAt ts k ";" → DoBind ts i (p,e) (k+1)

end
end Silmaril.Logic.Lem.Surface.Parser
