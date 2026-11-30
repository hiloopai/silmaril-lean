module
public import Silmaril.Formats.Lemon.Table.Construction.Witness.Defs
public import Silmaril.Formats.Lemon.Table.Construction.First.Defs
public import Silmaril.Formats.Lemon.Table.Construction.Propagation.Defs

@[expose] public section
namespace Silmaril.Formats.Lemon.Table.Construction.Lookahead

open Propagation (Address)

/-- Bit zero represents EOF. Terminal bits follow the declared grammar order. -/
def tokenIndex (g : Grammar) (name : String) : Option Nat :=
  (g.terminals.idxOf? name).map (· + 1)

def tokenMask (g : Grammar) (name : String) : Nat :=
  ((tokenIndex g name).map (fun bit => 2 ^ bit)).getD 0

def firstNames (first : First.Witness) (rhs : List Slot) : List String :=
  (First.prefixSlots first rhs).flatMap fun slot =>
    match slot with
    | .nonterminal name => (first.tokenFacts name).map (·.token)
    | _ => slot.terminals

def pack (g : Grammar) : List String → Nat
  | [] => 0
  | name :: names => tokenMask g name ||| pack g names

structure Suffix where
  nullable : Bool := false
  seeds : Nat := 0
  deriving DecidableEq, Inhabited, Repr

def suffixOf (g : Grammar) (first : First.Witness) (i : Dotted) : Option Suffix := do
  let p ← i.production g
  let .nonterminal _ ← p.rhs[i.dot]? | none
  let tail := p.rhs.toList.drop (i.dot + 1)
  return ⟨First.nullableSuffix first tail, pack g (firstNames first tail)⟩

structure ItemInfo where
  item : Dotted
  next : Option Slot
  /-- Only dot-zero items contribute a production to a local closure. -/
  lhs : Option String
  deriving DecidableEq, Repr

def itemInfo (g : Grammar) (item : Dotted) : ItemInfo :=
  ⟨item, item.next g, if item.dot == 0 then (item.production g).map (·.lhs) else none⟩

structure Tables where
  itemsAt : Nat → Option (Array ItemInfo)
  suffixAt : Dotted → Option Suffix

def sourceTables (g : Grammar) (lr : Witness) (first : First.Witness) : Tables where
  itemsAt := fun state => (lr.rowAt state).map fun row => ((row.items lr).map (itemInfo g)).toArray
  suffixAt := suffixOf g first

/-- Finite indexed copies of source-table projections, checked before graph replay. -/
structure Index where
  blocks : Array (Array (Array ItemInfo))
  suffixes : Array (Array (Option Suffix))
  deriving Repr

def Index.tables (cache : Index) (stateCount ruleCount : Nat) : Tables where
  itemsAt := fun state =>
    if state < stateCount then (cache.blocks[state / 32]?).bind (·[state % 32]?) else none
  suffixAt := fun i =>
    if i.rule < ruleCount then ((cache.suffixes[i.rule]?).bind (·[i.dot]?)).join else none

def checkItems (g : Grammar) (lr : Witness) (first : First.Witness) (cache : Index)
    (start count : Nat) : Bool :=
  (List.range' start count).all fun state =>
    decide ((cache.tables lr.rowCount g.rules.size).itemsAt state =
      (sourceTables g lr first).itemsAt state)

def checkSuffixes (g : Grammar) (first : First.Witness) (cache : Index) (start count : Nat) : Bool :=
  (List.range' start count).all fun rule =>
    g.rules[rule]?.any fun p =>
      let expected := (List.range p.rhs.size).toArray.map (fun dot => suffixOf g first ⟨rule, dot⟩)
      decide (cache.suffixes[rule]? = some expected)

def addresses (tables : Tables) (state : Nat) : List (Address × ItemInfo) :=
  ((tables.itemsAt state).map (·.toList)).getD [] |>.zipIdx |>.map
    (fun (item, index) => (⟨state, index⟩, item))

/-- The grammar-generated propagation destinations of an item. Shift
propagation follows the whole-slot edge. Nullable propagation stays in the
same state and reaches all dot-zero productions of the nonterminal. -/
def destinations (tables : Tables) (state : Nat) (row : Row) (i : ItemInfo) :
    List Address :=
  match i.next with
  | none => []
  | some slot =>
    let shifts := row.edges.flatMap fun (label, target) =>
      if label = slot then
        (addresses tables target).filterMap (fun (a, j) => if j.item = i.item.advance then some a else none)
      else []
    let children := match slot with
      | .nonterminal name =>
        if (tables.suffixAt i.item).any (·.nullable) then
          (addresses tables state).filterMap
            (fun (a, j) => if j.lhs = some name then some a else none)
        else []
      | _ => []
    shifts ++ children

/-- EOF comes from the start kernel. The other seeds come from FIRST of
each suffix following an item that predicts this dot-zero production. -/
def spontaneous (lr : Witness) (tables : Tables) (state : Nat) (row : Row)
    (i : ItemInfo) : Nat :=
  let initial := if state == lr.initial && row.kernel.any (fun j => j == i.item) then 1 else 0
  match i.lhs with
  | none => initial
  | some name =>
    ((tables.itemsAt state).map (·.toList)).getD [] |>.foldl (fun bits parent =>
      if parent.next = some (.nonterminal name) then
        bits ||| ((tables.suffixAt parent.item).map (·.seeds)).getD 0
      else bits) initial

def factsAt (lr : Witness) (tables : Tables) (a : Address) :
    Option (Nat × List Address) := do
  let row ← lr.rowAt a.state
  let items ← tables.itemsAt a.state
  let item ← items[a.item]?
  return (spontaneous lr tables a.state row item, destinations tables a.state row item)

/-- Least lookahead derivability in the graph obtained from the source slots,
nullable/FIRST suffixes, and LR(0) rows. -/
inductive Derives (g : Grammar) (lr : Witness) (first : First.Witness) : Address → Nat → Prop
  | seed {a facts bit} : factsAt lr (sourceTables g lr first) a = some facts →
      facts.1.testBit bit = true → Derives g lr first a bit
  | step {a b facts bit} : factsAt lr (sourceTables g lr first) a = some facts →
      b ∈ facts.2 → Derives g lr first a bit → Derives g lr first b bit

def checkLink (lr : Witness) (tables : Tables) (a : Address)
    (node : Propagation.Node) : Bool :=
  (factsAt lr tables a).any fun (seeds, edges) =>
    seeds == node.seeds &&
    edges.all (fun target => node.edges.any (fun b => decide (b = target))) &&
    node.edges.all (fun target => edges.any (fun b => decide (b = target)))

def checkLinks (lr : Witness) (tables : Tables) (graph : Propagation.Witness)
    (start count : Nat) : Bool :=
  (List.range' start count).all fun state =>
    (tables.itemsAt state).any fun items =>
      (graph.rowAt state).any fun nodes =>
        items.size == nodes.size &&
        (List.range nodes.size).all fun index =>
          nodes[index]?.any (checkLink lr tables ⟨state, index⟩)

end Silmaril.Formats.Lemon.Table.Construction.Lookahead
