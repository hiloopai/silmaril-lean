module
public import Silmaril.Formats.Lemon.Table.Fold.Defs
public import Silmaril.Formats.Lemon.Runtime.Defs

/-! Occurrence-sensitive forest derivations for Lemon's no-recovery profile. -/
@[expose] public section
namespace Silmaril.Formats.Lemon.Semantics

open Table (Grammar Key Lookahead Production RuleId effectiveLookup
  FoldStep FoldChain checkFoldChain foldLhs)
open Silmaril.Formats.Lemon.Runtime (Event)

structure Token (T : Type) where
  name : String
  payload : T
  deriving Repr

inductive Look (T : Type) where
  | token (token : Token T)
  | eof (payload : T)
  deriving Repr

def Look.key {T : Type} : Look T → Lookahead
  | .token item => .token item.name
  | .eof _ => .eof

/-- Leaves retain the original token. A frame records the terminal selected by lookup. -/
inductive Tree (T : Type) where
  | leaf (token : Token T)
  | node (rule : RuleId) (lhs : String) (children : List (Tree T))
  /-- Source node reconstructed for a certified unary goto fold. -/
  | folded (step : FoldStep) (child : Tree T)
  deriving Repr

def Tree.major {T : Type} : Tree T → Key
  | .leaf token => .terminal (.token token.name)
  | .node _ lhs _ => .nonterminal lhs
  | .folded step _ => .nonterminal step.lhs

def Tree.wrapFolds {T : Type} (tree : Tree T) : List FoldStep → Tree T
  | [] => tree
  | step :: steps => (Tree.folded step tree).wrapFolds steps

mutual
  /-- Projection to the values produced by the actual runtime callbacks. -/
  def Tree.eraseFolds {T : Type} : Tree T → Tree T
    | .leaf token => .leaf token
    | .node rule lhs children => .node rule lhs (Tree.eraseFoldForest children)
    | .folded _ child => child.eraseFolds

  def Tree.eraseFoldForest {T : Type} : List (Tree T) → List (Tree T)
    | [] => []
    | tree :: trees => tree.eraseFolds :: Tree.eraseFoldForest trees
end

mutual
  /-- The ordered token yield. A node with zero children has empty yield. -/
  def Tree.yield {T : Type} : Tree T → List (Token T)
    | .leaf token => [token]
    | .node _ _ children => Tree.yieldForest children
    | .folded _ child => child.yield

  def Tree.yieldForest {T : Type} : List (Tree T) → List (Token T)
    | [] => []
    | tree :: trees => tree.yield ++ Tree.yieldForest trees
end

inductive Action (Q : Type) where
  | shift (target : Q)
  | reduce (rule : RuleId)
  | accept
  | error
  | invalid
  deriving Repr, DecidableEq

/-- A row of committed actions, after conflict resolution and default selection.
Each direct cell commits to one action, including explicit errors. -/
structure Row (Q : Type) where
  direct : List (Lookahead × Action Q)
  default : Action Q
  gotos : List (String × Q)

/-- The normalized control graph is finite. A pending reduction can be represented
by a row with just a default reduction, and a start goto by an accepting row.
Edges are independently supplied labeled predecessor data for checking RHS slots. -/
structure Policy (Q : Type) where
  grammar : Grammar
  initial : Q
  rows : List (Q × Row Q)
  edges : List (Q × Key × Q)
  /-- Sparse chains indexed by exposed control and the original goto symbol. -/
  folds : List ((Q × String) × List FoldStep) := []

variable {Q T : Type} [DecidableEq Q]

def Policy.production (policy : Policy Q) (id : RuleId) : Option Production :=
  policy.grammar.rules.find? (fun rule => rule.id == id)

def Policy.goto (policy : Policy Q) (source : Q) (lhs : String) : Option Q :=
  (policy.rows.lookup source).bind (fun row => row.gotos.lookup lhs)

def Policy.fold (policy : Policy Q) (source : Q) (lhs : String) : List FoldStep :=
  (policy.folds.lookup (source, lhs)).getD []

def Policy.gotoLabel (policy : Policy Q) (source : Q) (lhs : String) : Key :=
  .nonterminal (foldLhs lhs (policy.fold source lhs))

def knownInput (grammar : Grammar) : Lookahead → Bool
  | .eof => true
  | .token name => grammar.terminals.contains name

/-- The optional key records the cell that won. A default does not select a
terminal slot. Precedence applies to the committed cells before substitution. -/
def selectRow (grammar : Grammar) (row : Option (Row Q)) (look : Lookahead) :
    Option Lookahead × Action Q :=
  if !knownInput grammar look then (none, .invalid)
  else match row with
  | none => (none, .invalid)
  | some row => effectiveLookup
      (fun key => (row.direct.lookup key).map (some key, ·))
      grammar.fallback grammar.wildcard (none, row.default) look

def Policy.select (policy : Policy Q) (source : Q) (look : Lookahead) :
    Option Lookahead × Action Q :=
  selectRow policy.grammar (policy.rows.lookup source) look

def matchesSlot : Table.Slot → Key → Prop
  | .terminal expected, .terminal (.token actual) => expected = actual
  | .multiTerminal members, .terminal (.token actual) => actual ∈ members
  | .nonterminal expected, .nonterminal actual => expected = actual
  | _, _ => False

instance (slot : Table.Slot) (key : Key) : Decidable (matchesSlot slot key) :=
  match slot, key with
  | .terminal expected, .terminal (.token actual) => inferInstanceAs (Decidable (expected = actual))
  | .multiTerminal members, .terminal (.token actual) => inferInstanceAs (Decidable (actual ∈ members))
  | .nonterminal expected, .nonterminal actual => inferInstanceAs (Decidable (expected = actual))
  | .terminal _, .terminal .eof | .multiTerminal _, .terminal .eof
  | .nonterminal _, .terminal _ | .terminal _, .nonterminal _ | .multiTerminal _, .nonterminal _ =>
    inferInstanceAs (Decidable False)

/-- Exact arity and slot membership, including ordered compound slots. -/
inductive Matches : List Table.Slot → List Key → Prop where
  | nil : Matches [] []
  | cons {slot slots label labels} (head : matchesSlot slot label) (tail : Matches slots labels) :
      Matches (slot :: slots) (label :: labels)

structure Frame (Q T : Type) where
  control : Q
  label : Key
  tree : Tree T

def Policy.top (policy : Policy Q) (stack : List (Frame Q T)) : Q :=
  (stack.head?.map Frame.control).getD policy.initial

/-- Top-first forest. Each frame remembers the grammar label on its incoming edge. -/
inductive Path (policy : Policy Q) : List (Frame Q T) → Prop where
  | nil : Path policy []
  | cons {stack : List (Frame Q T)} {frame : Frame Q T} (rest : Path policy stack)
      (edge : (policy.top stack, frame.label, frame.control) ∈ policy.edges) :
      Path policy (frame :: stack)

/-- Check all predecessors to the depth of the RHS, with the sentinel as the
only empty stack. At depth zero a goto must exist on the exposed control. -/
def Policy.window (policy : Policy Q) (lhs : String) : List Table.Slot → Q → Prop
  | [], q => (policy.goto q lhs).isSome = true
  | slot :: slots, q => q ≠ policy.initial ∧ ∀ edge ∈ policy.edges, edge.2.2 = q →
      matchesSlot slot edge.2.1 ∧ policy.window lhs slots edge.1

/-- A stack top is the sentinel or the target of its last incoming edge. -/
def Policy.LiveTop (policy : Policy Q) (q : Q) : Prop :=
  q = policy.initial ∨ ∃ edge ∈ policy.edges, edge.2.2 = q

/-- Grammar obligations on a finite control graph and bounded RHS windows. -/
structure Local (policy : Policy Q) : Prop where
  shift : ∀ q look target, (policy.select q look).2 = .shift target →
    ∃ name, (policy.select q look).1 = some (.token name) ∧
      (q, .terminal (.token name), target) ∈ policy.edges
  reduce : ∀ q look id, policy.LiveTop q → (policy.select q look).2 = .reduce id →
    ∃ prod, policy.production id = some prod ∧ policy.window prod.lhs prod.rhs.toList.reverse q
  goto : ∀ q lhs target, policy.goto q lhs = some target →
    FoldChain policy.production lhs (policy.fold q lhs) ∧
    (q, policy.gotoLabel q lhs, target) ∈ policy.edges
  root : ∀ q label, (policy.initial, label, q) ∈ policy.edges →
    (policy.select q .eof).2 = .accept → label = .nonterminal policy.grammar.start

def Policy.inputs (policy : Policy Q) : List Lookahead :=
  .eof :: policy.grammar.terminals.map Lookahead.token

def Policy.hasEdge (policy : Policy Q) (edge : Q × Key × Q) : Bool :=
  policy.edges.any (fun item => decide (edge = item))

def Policy.checkWindow (policy : Policy Q) (lhs : String) : List Table.Slot → Q → Bool
  | [], q => (policy.goto q lhs).isSome
  | slot :: slots, q => decide (q ≠ policy.initial) && policy.edges.all fun edge =>
      if edge.2.2 = q then
        decide (matchesSlot slot edge.2.1) && policy.checkWindow lhs slots edge.1
      else true

def Policy.liveTop (policy : Policy Q) (q : Q) : Bool :=
  decide (q = policy.initial) || policy.edges.any (fun edge => decide (edge.2.2 = q))

def Policy.checkCell (policy : Policy Q) (q : Q) (choice : Option Lookahead × Action Q) : Bool :=
  match choice with
  | (some (.token name), .shift target) => policy.hasEdge (q, .terminal (.token name), target)
  | (_, .shift _) => false
  | (_, .reduce id) =>
    if policy.liveTop q then
      match policy.production id with
      | none => false
      | some prod => policy.checkWindow prod.lhs prod.rhs.toList.reverse q
    else true
  | _ => true

def Policy.checkRoot (policy : Policy Q) (edge : Q × Key × Q) : Bool :=
  if edge.1 = policy.initial then
    match (policy.select edge.2.2 .eof).2 with
    | .accept => decide (edge.2.1 = .nonterminal policy.grammar.start)
    | _ => true
  else true

def Policy.checkRow (policy : Policy Q) (q : Q) (row : Row Q) : Bool :=
  (policy.checkCell q (none, row.default) &&
    row.direct.all (fun (look, act) => policy.checkCell q (some look, act))) &&
  row.gotos.all (fun (lhs, target) =>
    checkFoldChain policy.production lhs (policy.fold q lhs) &&
    policy.hasEdge (q, policy.gotoLabel q lhs, target))

/-- Check each stored cell and row default once. Fallback and wildcard reuse
stored cells. A reduction on a possible stack top checks predecessor windows
of its arity, including an explicit check for underflow. -/
def Policy.check (policy : Policy Q) : Bool :=
  policy.rows.all (fun (q, row) => policy.checkRow q row) &&
  policy.edges.all policy.checkRoot

/-- Observation of a grammar reduction includes its untouched lookahead and
its abstract syntax, independently of SQLite's C callback effects. -/
abbrev Trace (T : Type) := List (Event Key RuleId (Look T × Tree T))

inductive Outcome (Q T : Type) where
  | shifted (stack : List (Frame Q T))
  | accepted (root : Frame Q T)

/-- Read a top-first stack from left to right. -/
def stackYield (stack : List (Frame Q T)) : List (Token T) :=
  Tree.yieldForest (stack.reverse.map Frame.tree)

def Outcome.yield : Outcome Q T → List (Token T)
  | .shifted stack => stackYield stack
  | .accepted root => root.tree.yield

def Look.consumed : Look T → List (Token T)
  | .token item => [item]
  | .eof _ => []

/-- A finite derivation on a forest. RHS slots are compared in stack order;
node children and yields are in source order. Each constructor counts one
committed decision. The bound includes the implicit sentinel. -/
inductive Derives (policy : Policy Q) (capacity : Nat) (look : Look T) :
    List (Frame Q T) → Outcome Q T → Trace T → Nat → Prop where
  | terminal {stack target name token} (input : look = .token token)
      (chosen : policy.select (policy.top stack) look.key = (some (.token name), .shift target))
      (room : stack.length + 1 < capacity) :
      Derives policy capacity look stack
        (.shifted (⟨target, .terminal (.token name), .leaf token⟩ :: stack))
        [.shift (.terminal (.token token.name))] 1
  | production {stack out trace n id prod popped rest target}
      (chosen : (policy.select (policy.top stack) look.key).2 = .reduce id)
      (rule : policy.production id = some prod)
      (split : stack = popped ++ rest)
      (rhs : Matches prod.rhs.toList.reverse (popped.map Frame.label))
      (goto : policy.goto (policy.top rest) prod.lhs = some target)
      (fold : FoldChain policy.production prod.lhs (policy.fold (policy.top rest) prod.lhs))
      (room : rest.length + 1 < capacity)
      (next : Derives policy capacity look
        (⟨target, policy.gotoLabel (policy.top rest) prod.lhs,
          (Tree.node id prod.lhs (popped.reverse.map Frame.tree)).wrapFolds
            (policy.fold (policy.top rest) prod.lhs)⟩ :: rest) out trace n) :
      Derives policy capacity look stack out
        (.reduce id :: .effect (look, .node id prod.lhs
          (popped.reverse.map (Tree.eraseFolds ∘ Frame.tree))) :: trace) (n+1)
  | start {root payload} (input : look = .eof payload)
      (chosen : (policy.select root.control .eof).2 = .accept)
      (start : root.label = .nonterminal policy.grammar.start) :
      Derives policy capacity look [root] (.accepted root) [.accept] 1

/-- A successful stream consists of one derived shift for every raw token,
then a start derivation on the distinguished EOF. The final index is the
maximum number of decisions in any one push. -/
inductive Stream (policy : Policy Q) (capacity : Nat) (eof : T) :
    List (Token T) → List (Frame Q T) → Frame Q T → Trace T → Nat → Prop where
  | eof {stack root trace n}
      (finish : Derives policy capacity (.eof eof) stack (.accepted root) trace n) :
      Stream policy capacity eof [] stack root trace n
  | token {token tokens stack middle root trace rest n k}
      (head : Derives policy capacity (.token token) stack (.shifted middle) trace n)
      (tail : Stream policy capacity eof tokens middle root rest k) :
      Stream policy capacity eof (token :: tokens) stack root (trace ++ rest) (max n k)

end Silmaril.Formats.Lemon.Semantics
