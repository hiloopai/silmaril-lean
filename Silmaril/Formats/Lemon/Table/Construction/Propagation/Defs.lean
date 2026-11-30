module

@[expose] public section
namespace Silmaril.Formats.Lemon.Table.Construction.Propagation

structure Address where
  state : Nat
  item : Nat
  deriving DecidableEq, Repr

/-- A mask whose bits came source the seed or one earlier group on an incoming edge. -/
structure Group where
  bits : Nat
  rank : Nat
  origin : Option (Address × Nat)
  deriving Repr

structure Node where
  seeds : Nat
  edges : List Address
  bits : Nat
  groups : Array Group
  deriving Repr

structure Witness where
  /-- Blocks of 32 state rows, each indexed by the row's item order. -/
  blocks : Array (Array (Array Node))
  rowCount : Nat
  deriving Repr

def Witness.rowAt (w : Witness) (state : Nat) : Option (Array Node) :=
  if state < w.rowCount then (w.blocks[state / 32]?).bind (·[state % 32]?) else none

def Witness.nodeAt (w : Witness) (a : Address) : Option Node :=
  (w.rowAt a.state).bind (·[a.item]?)

def Witness.contains (w : Witness) (a : Address) (token : Nat) : Bool :=
  (w.nodeAt a).any fun node => node.bits.testBit token

/-- Least propagation from the stored seed masks along the stored graph. -/
inductive Derives (w : Witness) : Address → Nat → Prop
  | seed {a n bit} : w.nodeAt a = some n → n.seeds.testBit bit = true → Derives w a bit
  | step {a b n bit} : w.nodeAt a = some n → b ∈ n.edges → Derives w a bit → Derives w b bit

def subset (a b : Nat) : Bool := (a &&& b) == a

def union : List Group → Nat
  | [] => 0
  | group :: rest => group.bits ||| union rest

def checkGroup (w : Witness) (a : Address) (node : Node) (group : Group) : Bool :=
  match group.origin with
  | none => subset group.bits node.seeds
  | some (source, index) =>
    (w.nodeAt source).any fun predecessor =>
      (predecessor.edges.any fun edge => decide (edge = a)) &&
      predecessor.groups[index]?.any fun parent =>
        parent.rank < group.rank && subset group.bits parent.bits

def checkNode (w : Witness) (a : Address) (node : Node) : Bool :=
  subset node.seeds node.bits &&
  node.edges.all (fun target => (w.nodeAt target).any fun next => subset node.bits next.bits) &&
  (node.bits == union node.groups.toList) &&
  node.groups.toList.all (checkGroup w a node)

def checkRows (w : Witness) (start count : Nat) : Bool :=
  (List.range' start count).all fun state =>
    (w.rowAt state).any fun row =>
      (List.range row.size).all fun item => row[item]?.any (checkNode w ⟨state, item⟩)

end Silmaril.Formats.Lemon.Table.Construction.Propagation
