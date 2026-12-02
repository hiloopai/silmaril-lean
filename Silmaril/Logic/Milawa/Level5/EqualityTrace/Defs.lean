module

public import Silmaril.Logic.Milawa.Level5.Fixed.Defs

@[expose] public section

namespace Silmaril.Milawa.Level5.EqualityTrace

open Formula (por)
open Fixed (Relation)

def constantSize : Object → Nat
  | .nat n => n
  | .symbol _ => 1
  | .cons a b => 1 + constantSize a + constantSize b

def objectLess : Object → Object → Bool
  | .nat a, .nat b => a < b
  | .nat _, _ => true
  | _, .nat _ => false
  | .symbol a, .symbol b =>
    List.lex a.toList b.toList (fun x y => decide (x.toNat < y.toNat))
  | .symbol _, .cons .. => true
  | .cons .., .symbol _ => false
  | .cons la ra, .cons lb rb => if la = lb then objectLess ra rb else objectLess la lb

def objectList (items : List Object) : Object := items.foldr .cons .nil

mutual
  def termObject : Term → Object
    | .var v => .symbol v
    | .quote x => objectList [.symbol "QUOTE", x]
    | .call f as => .cons (.symbol f) (argsObject as)
    | .lambda fs body as =>
      .cons (objectList [.symbol "LAMBDA", objectList (fs.map Object.symbol), termObject body])
        (argsObject as)

  def argsObject : Arguments → Object
    | .nil => .nil
    | .cons t ts => .cons (termObject t) (argsObject ts)
end

mutual
  def termCounts : Term → Nat × Nat × Nat
    | .var _ => (1, 0, 0)
    | .quote v => (0, 0, constantSize v)
    | .call _ as | .lambda _ _ as =>
      let (vs, fs, cs) := argsCounts as
      (vs, fs + 1, cs)

  def argsCounts : Arguments → Nat × Nat × Nat
    | .nil => (0, 0, 0)
    | .cons t ts =>
      let (v, f, c) := termCounts t
      let (vs, fs, cs) := argsCounts ts
      (v + vs, f + fs, c + cs)
end

/-- The pinned order counts variables, calls and quoted data before comparing
the encoded terms. The counts for applied lambdas visit only the actuals. -/
def termLess (a b : Term) : Bool :=
  let (av, af, ac) := termCounts a
  let (bv, bf, bc) := termCounts b
  if av != bv then decide (av < bv)
  else if af != bf then decide (af < bf)
  else if ac != bc then decide (ac < bc)
  else objectLess (termObject a) (termObject b)

def negativeGuts : Term → Option Term
  | .call "NOT" (.cons x .nil) => some x
  | .call "IF" (.cons x (.cons (.quote (.symbol "NIL")) (.cons (.quote (.symbol "T")) .nil))) =>
    some x
  | .call "EQUAL" (.cons (.quote (.symbol "NIL")) (.cons b .nil))
  | .call "IFF" (.cons (.quote (.symbol "NIL")) (.cons b .nil)) => some b
  | .call "EQUAL" (.cons a (.cons (.quote (.symbol "NIL")) .nil))
  | .call "IFF" (.cons a (.cons (.quote (.symbol "NIL")) .nil)) => some a
  | _ => none

def isConstant : Term → Bool
  | .quote _ => true
  | _ => false

structure Hypbox where
  left : List Term
  right : List Term
  deriving Repr

def Hypbox.wellFormed (ctx : Context) (box : Hypbox) : Bool :=
  (box.left ++ box.right).all (fun t => t.wellFormed ctx.hasArity (fun _ => true))

def Hypbox.formula (box : Hypbox) : Option Formula :=
  match box.left, box.right with
  | [], [] => none
  | a :: as, [] | [], a :: as => some (clause a as)
  | a :: as, b :: bs => some (por (clause a as) (clause b bs))

/-- List tests use the cons spine. Leaf equality against a constructed trace
also tests whether the final atom is NIL, recorded by `proper`. -/
inductive Trace where
  | node (method : String) (relation : Relation) (lhs rhs : Term)
      (children : List Trace) (proper : Bool)
  deriving Repr

def Trace.relation : Trace → Relation
  | .node _ rel _ _ _ _ => rel

def Trace.lhs : Trace → Term
  | .node _ _ t _ _ _ => t

def Trace.rhs : Trace → Term
  | .node _ _ _ t _ _ => t

def Trace.equation (trace : Trace) : Formula :=
  Level5.equation trace.relation.name trace.lhs trace.rhs

def orderedPair (a b : Term) : Term × Term :=
  if termLess a b then (a, b) else (b, a)

def namedArgs (name : String) : Term → Option (Term × Term)
  | .call f (.cons a (.cons b .nil)) => if f = name then some (a, b) else none
  | _ => none

def namedPair (name : String) (t : Term) : Option (Term × Term) := do
  let (a, b) ← namedArgs name t
  if termLess a b then some (a, b)
  else if termLess b a then some (b, a)
  else none

def leafPair (method : String) (hyp : Term) : Option (Term × Term) :=
  match method with
  | "PRIMARY" => negativeGuts hyp >>= namedPair "EQUAL"
  | "DIRECT-IFF" => negativeGuts hyp >>= namedPair "IFF"
  | "SECONDARY" => if hyp = nil then none else some (orderedPair nil hyp)
  | "NEGATIVE-IFF" => do
    let a ← negativeGuts hyp
    if isConstant a && a != nil then none else some (orderedPair truth a)
  | _ => none

def transitiveRelations (rel : Relation) (a b : Trace) : Bool :=
  rel == .iff || (a.relation == .equal && b.relation == .equal)

def Trace.localOk (box : Hypbox) : Trace → Bool
  | .node m rel a b children proper =>
    match m, children with
    | "PRIMARY", [] | "SECONDARY", [] =>
      proper && rel == .equal && (box.left ++ box.right).any
        (fun t => leafPair m t == some (a, b))
    | "DIRECT-IFF", [] | "NEGATIVE-IFF", [] =>
      proper && rel == .iff && (box.left ++ box.right).any
        (fun t => leafPair m t == some (a, b))
    | "TRANS1", [x, y] =>
      decide (a = x.lhs ∧ x.rhs = y.lhs ∧ b = y.rhs) && transitiveRelations rel x y
    | "TRANS2", [x, y] =>
      decide (x.lhs = y.lhs ∧ a = x.rhs ∧ b = y.rhs) && transitiveRelations rel x y
    | "TRANS3", [x, y] =>
      decide (a = x.lhs ∧ b = y.lhs ∧ x.rhs = y.rhs) && transitiveRelations rel x y
    | "WEAKENING", [x] => decide (rel = .iff ∧ a = x.lhs ∧ b = x.rhs)
    | _, _ => false

mutual
  def Trace.sourceOk (box : Hypbox) : Trace → Bool
    | t@(.node _ _ a b children _) =>
      a.syntaxOk && b.syntaxOk && termLess a b && t.localOk box && tracesOk box children

  def tracesOk (box : Hypbox) : List Trace → Bool
    | [] => true
    | t :: ts => t.sourceOk box && tracesOk box ts
end

mutual
  def Trace.wellFormed (ctx : Context) : Trace → Bool
    | .node _ _ a b children _ =>
      a.wellFormed ctx.hasArity (fun _ => true) && b.wellFormed ctx.hasArity (fun _ => true) &&
      traceAritiesOk ctx children

  def traceAritiesOk (ctx : Context) : List Trace → Bool
    | [] => true
    | t :: ts => t.wellFormed ctx && traceAritiesOk ctx ts
end

def Trace.contradiction (t : Trace) : Bool :=
  (match t.relation with
   | .iff => t.lhs == nil && t.rhs == truth
   | .equal => isConstant t.lhs && isConstant t.rhs && t.lhs != t.rhs) ||
  negativeGuts t.rhs == some t.lhs

def sourceOk (ctx : Context) (contradiction : Bool) (claim : Formula)
    (premises : List Formula) (trace : Trace) (box : Hypbox) : Bool :=
  premises.isEmpty && box.wellFormed ctx && trace.sourceOk box &&
    (if contradiction then trace.contradiction && trace.wellFormed ctx else true) &&
    match box.formula with
    | none => false
    | some p => claim == (if contradiction then p else por p trace.equation)

end Silmaril.Milawa.Level5.EqualityTrace
