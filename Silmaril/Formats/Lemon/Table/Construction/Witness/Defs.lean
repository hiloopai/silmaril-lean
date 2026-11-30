module
public import Silmaril.Formats.Lemon.Table.Defs

@[expose] public section
namespace Silmaril.Formats.Lemon.Table.Construction

/-- A dotted production, indexed by position in the active source grammar.
`production` recovers the production's stable source occurrence. -/
structure Dotted where
  rule : Nat
  dot : Nat
  deriving DecidableEq, BEq, Repr

def Dotted.production (g : Grammar) (i : Dotted) : Option Production :=
  g.rules[i.rule]?

def Dotted.next (g : Grammar) (i : Dotted) : Option Slot :=
  (i.production g).bind (fun p => p.rhs[i.dot]?)

def Dotted.valid (g : Grammar) (i : Dotted) : Bool :=
  (i.production g).any (fun p => i.dot ≤ p.rhs.size)

def Dotted.advance (i : Dotted) : Dotted := ⟨i.rule, i.dot + 1⟩

def Dotted.le (a b : Dotted) : Bool :=
  a.rule < b.rule || (a.rule == b.rule && a.dot ≤ b.dot)

def Dotted.lt (a b : Dotted) : Bool :=
  a.rule < b.rule || (a.rule == b.rule && a.dot < b.dot)

def ordered : List Dotted → Bool
  | a :: b :: rest => a.lt b && ordered (b :: rest)
  | _ => true

/-- All dot-zero items with this LHS, in active source order. -/
def starts (g : Grammar) (name : String) : List Dotted :=
  g.rules.toList.zipIdx.filterMap fun (p, r) =>
    if p.lhs == name then some ⟨r, 0⟩ else none

inductive Closure (g : Grammar) (kernel : List Dotted) : Dotted → Prop
  | root {i} : i ∈ kernel → Closure g kernel i
  | expand {parent child name} : Closure g kernel parent →
      parent.next g = some (.nonterminal name) → child ∈ starts g name → Closure g kernel child

/-- Each expansion index entry must agree with the grammar's complete LHS group. -/
structure Expansion where
  name : String
  items : List Dotted
  deriving Repr

structure Row where
  kernel : List Dotted
  /-- An expansion group paired with an item already available when it is added. -/
  expansions : List (Nat × Dotted)
  edges : List (Slot × Nat)
  parent : Nat
  depth : Nat
  deriving Repr

structure Witness where
  groups : Array Expansion
  /-- Consecutive blocks of 32 state indices. The last block may be short. -/
  blocks : Array (Array Row)
  rowCount : Nat
  initial : Nat
  deriving Repr

def Witness.rowAt (w : Witness) (s : Nat) : Option Row :=
  if s < w.rowCount then (w.blocks[s / 32]?).bind (·[s % 32]?) else none

/-- Structural insertion keeps closed row replay reducible in the kernel.
The lists being sorted are local to a single state. -/
def insertItem (i : Dotted) : List Dotted → List Dotted
  | [] => [i]
  | j :: rest => if i.le j then i :: j :: rest else j :: insertItem i rest

def sortItems (items : List Dotted) : List Dotted :=
  items.foldr insertItem []

def Row.items (row : Row) (w : Witness) : List Dotted :=
  sortItems (row.kernel ++ row.expansions.flatMap fun (k, _) =>
    (w.groups[k]?.map (·.items)).getD [])

/-- The canonical outgoing kernel on a whole source slot (including compounds). -/
def advance (g : Grammar) (items : List Dotted) (slot : Slot) : List Dotted :=
  items.filterMap fun i => if i.next g = some slot then some i.advance else none

/-- The start state and any state reached by a sequence of checked goto edges. -/
inductive Reachable (w : Witness) : Nat → Prop
  | start : Reachable w w.initial
  | step {s : Nat} {row : Row} {slot : Slot} {t : Nat} : Reachable w s →
      w.rowAt s = some row → (slot, t) ∈ row.edges → Reachable w t

def checkGroup (g : Grammar) (group : Expansion) : Bool :=
  decide (group.items = starts g group.name)

def checkExpansions (g : Grammar) (w : Witness) (items : List Dotted) :
    List (Nat × Dotted) → Bool
  | [] => true
  | (k, parent) :: rest =>
    match w.groups[k]? with
    | none => false
    | some group =>
      items.any (fun i => decide (i = parent)) &&
      decide (parent.next g = some (.nonterminal group.name)) &&
      checkExpansions g w (items ++ group.items) rest

def checkClosed (g : Grammar) (w : Witness) (row : Row) (items : List Dotted) : Bool :=
  let names := row.expansions.filterMap fun (k, _) => w.groups[k]?.map (·.name)
  items.all fun i =>
    match i.next g with
    | some (.nonterminal name) => names.contains name
    | _ => true

def checkEdges (g : Grammar) (w : Witness) (row : Row) (items : List Dotted) : Bool :=
  (row.edges.all fun (slot, target) =>
    let kernel := advance g items slot
    !kernel.isEmpty && decide ((w.rowAt target).map (·.kernel) = some kernel)) &&
  (items.all fun i => match i.next g with
    | none => true
    | some slot => row.edges.any fun edge => decide (edge.1 = slot))

/-- Binary search provides a single index for a kernel. Each row checks that
the search returns its own index, which suffices to rule out duplicate kernels. -/
def locate (w : Witness) (kernel : List Dotted) (lo hi : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if lo < hi then
      let mid := (lo + hi) / 2
      (w.rowAt mid).bind fun row =>
        if row.kernel = kernel then some mid
        else if List.lex row.kernel kernel Dotted.lt then locate w kernel (mid + 1) hi fuel
        else locate w kernel lo mid fuel
    else none

def checkParent (w : Witness) (s : Nat) (row : Row) : Bool :=
  s == w.initial ||
  ((w.rowAt row.parent).any fun parent =>
    parent.depth < row.depth && parent.edges.any (fun edge => edge.2 == s))

def checkInitial (g : Grammar) (w : Witness) : Bool :=
  decide ((w.rowAt w.initial).map (·.kernel) = some (starts g g.start))

def checkRow (g : Grammar) (w : Witness) (s : Nat) (row : Row) : Bool :=
  let items := row.items w
  !row.kernel.isEmpty &&
  ordered row.kernel &&
  ordered items &&
  decide row.edges.Nodup &&
  row.kernel.all (·.valid g) &&
  decide (locate w row.kernel 0 w.rowCount w.rowCount = some s) &&
  checkParent w s row &&
  checkExpansions g w row.kernel row.expansions &&
  checkClosed g w row items &&
  checkEdges g w row items

/-- Check a range of expansion-index entries by their array positions. -/
def checkGroups (g : Grammar) (w : Witness) (start count : Nat) : Bool :=
  (List.range' start count).all fun i => w.groups[i]?.any (checkGroup g)

/-- Check a range of states. Chunk proofs can cover disjoint intervals. -/
def checkRows (g : Grammar) (w : Witness) (start count : Nat) : Bool :=
  (List.range' start count).all fun i => (w.rowAt i).any (checkRow g w i)

structure Exact (g : Grammar) (w : Witness) : Prop where
  initial : (w.rowAt w.initial).map (·.kernel) = some (starts g g.start)
  total : ∀ {s : Nat}, s < w.rowCount → ∃ row, w.rowAt s = some row
  kernels : ∀ {s t : Nat} {a b : Row}, w.rowAt s = some a → w.rowAt t = some b →
    a.kernel = b.kernel → s = t
  nonempty : ∀ {s : Nat} {row : Row}, w.rowAt s = some row → row.kernel ≠ []
  kernelOrder : ∀ {s : Nat} {row : Row}, w.rowAt s = some row →
    row.kernel.Pairwise (fun a b => a.lt b)
  itemOrder : ∀ {s : Nat} {row : Row}, w.rowAt s = some row →
    (row.items w).Pairwise (fun a b => a.lt b)
  edgeDistinct : ∀ {s : Nat} {row : Row}, w.rowAt s = some row → row.edges.Nodup
  reachable : ∀ {s : Nat} {row : Row}, w.rowAt s = some row → Reachable w s
  valid : ∀ {s : Nat} {row : Row} {i : Dotted}, w.rowAt s = some row → i ∈ row.items w → i.valid g = true
  closure : ∀ {s : Nat} {row : Row} {i : Dotted}, w.rowAt s = some row →
    (i ∈ row.items w ↔ Closure g row.kernel i)
  edges : ∀ {s t : Nat} {row : Row} {slot : Slot}, w.rowAt s = some row →
    ((slot, t) ∈ row.edges ↔
      advance g (row.items w) slot ≠ [] ∧
      (w.rowAt t).map (·.kernel) = some (advance g (row.items w) slot))
  outgoing : ∀ {s : Nat} {row : Row} {i : Dotted} {slot : Slot}, w.rowAt s = some row →
    i ∈ row.items w → i.next g = some slot → ∃ t, (slot, t) ∈ row.edges

end Silmaril.Formats.Lemon.Table.Construction
