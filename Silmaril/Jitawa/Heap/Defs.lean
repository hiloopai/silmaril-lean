module

public import Silmaril.Containers.Cas.Defs

/-!
# Jitawa heaps: dense syntax arenas, copying compaction and certified epochs

**Experimental API**: definitions and statements may change.

A clean-room model of the heap a Jitawa-style checker runtime keeps for S-expressions, after
the published design of Jitawa (Myreen and Davis, *A verified runtime for a verified theorem
prover*, ITP 2011) and its copying collector. This module contains no code taken from the
Milawa or ACL2 sources; every definition is written from the specification below.

1. **Dense syntax arenas** (`DenseArena`). Nodes live in one array, addressed by `NodeId`
   (0-based, `u32`-sized; `toOneBased` and `ofOneBased` convert to the 1-based ids of the
   `vc.cov.milawa.arena.v1` wire form). Leaves index side tables of symbols, integers, strings
   and foreign imports (`SyntaxNode`). `WellFormed` asks that a `cons` at index `i` point
   strictly below `i` (so the arena is a DAG in topological order) and that every table index
   is in bounds; `Canonical` asks for hash-consing: no node and no table entry occurs twice.
   `decode` reads a node back as an `SExp`; `decodeWith` resolves imports with a supplied
   resolver. `intern` adds an `SExp`, reusing every node and table entry already present.
2. **Copying compaction** (`GcCompaction`). A forwarding map (`FwdMap`) sends the nodes
   reachable from a list of roots to a compact target arena, monotonically (so the target is
   again in topological order), copying leaves and renaming `cons` children through the map.
   **Ordered maps** (`OrdMap`) are sorted association lists, the leaf level of a Prolly tree;
   `OrdMap.diff` is the merge that `Map::diff_iter` performs, specified by `OrdMap.entryAt`.
3. **Foreign imports over a content-addressed store** (`Silmaril.Containers.Cas.Store`).
   `decodeForeign S fuel a i` resolves each import digest in the store `S` and decodes the
   arena found there at its top node, up to `fuel` nested stores deep. `ImportClosure` is the set
   of digests such a decode may consult: the witness a CARv2 cache must carry.
4. **Certified epochs** (`AuthorityState`, `AuthorityStep`). The checker's authority moves
   through eleven cumulative levels. It moves only by an `EpochPromotionClaim` whose proof
   action was accepted and whose target is the next level; every other outcome leaves it alone.
   `runAction` evaluates a recorded proof action against a store.

The theorems are in `Silmaril.Jitawa.Heap.Thms`.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Jitawa.Heap

open Silmaril.Containers.Cas

/-! ## Node identifiers -/

/-- **A node identifier**: a 0-based index into an arena's node array. -/
abbrev NodeId : Type := Nat

/-- Node identifiers are stored as unsigned 32-bit integers. -/
def NodeId.Fits32 (i : NodeId) : Prop := i < 2 ^ 32

/-- The 1-based identifier of the wire form (`0` there is reserved for "no node"). -/
def toOneBased (i : NodeId) : Nat := i + 1

/-- The 0-based identifier of a 1-based one; `0` names no node. -/
def ofOneBased : Nat → Option NodeId
  | 0 => none
  | j + 1 => some j

/-! ## Arenas and S-expressions -/

/-- **An arena node** (`vc.cov.milawa.arena.v1`): leaves index the side tables, `cons` names two
earlier nodes, `importRef` names an entry of the import table. -/
inductive SyntaxNode where
  | nil
  | sym (idx : Nat)
  | int (idx : Nat)
  | str (idx : Nat)
  | cons (car cdr : NodeId)
  | importRef (idx : Nat)
  deriving DecidableEq, Repr

/-- **A dense arena**: the node array and its side tables. Imports name foreign arenas by digest
(`D`). -/
structure DenseArena (D : Type) where
  nodes : List SyntaxNode
  syms : List String
  ints : List Int
  strs : List String
  imports : List D
  deriving DecidableEq, Repr

/-- **S-expressions**, the decoded form. `ref d` is an import that was not resolved. -/
inductive SExp (D : Type) where
  | nil
  | sym (s : String)
  | int (n : Int)
  | str (s : String)
  | cons (car cdr : SExp D)
  | ref (d : D)
  deriving DecidableEq, Repr

namespace DenseArena

variable {D : Type}

/-- The arena with no nodes and empty tables. -/
def empty : DenseArena D := ⟨[], [], [], [], []⟩

/-- Every node identifier of the arena, and the 1-based ones, fit in 32 bits. -/
def Fits32 (a : DenseArena D) : Prop := a.nodes.length < 2 ^ 32

/-- The node that a foreign reference to this arena denotes: the last one. -/
def top (a : DenseArena D) : NodeId := a.nodes.length - 1

/-- `n` may sit at index `i` of `a`: `cons` children point strictly below `i`, and table indices
are in bounds. -/
def NodeOk (a : DenseArena D) (i : NodeId) : SyntaxNode → Prop
  | .nil => True
  | .sym k => k < a.syms.length
  | .int k => k < a.ints.length
  | .str k => k < a.strs.length
  | .cons x y => x < i ∧ y < i
  | .importRef k => k < a.imports.length

/-- **Well-formedness**: every node is `NodeOk` at its index, so the arena is a DAG listed in
topological order and every table reference resolves. -/
def WellFormed (a : DenseArena D) : Prop := ∀ i n, a.nodes[i]? = some n → a.NodeOk i n

/-- **Canonical (hash-consed) arenas**: no node and no table entry occurs twice. -/
def Canonical (a : DenseArena D) : Prop :=
  a.nodes.Nodup ∧ a.syms.Nodup ∧ a.ints.Nodup ∧ a.strs.Nodup ∧ a.imports.Nodup

/-- `b` extends `a`: the node array and every table of `a` are prefixes of those of `b`. -/
def Extends (a b : DenseArena D) : Prop :=
  a.nodes <+: b.nodes ∧ a.syms <+: b.syms ∧ a.ints <+: b.ints ∧ a.strs <+: b.strs ∧
    a.imports <+: b.imports

/-- **Decoding** with a resolver for imports. Well-founded on the node index: a `cons` whose
children do not point strictly below it decodes to nothing, so `decodeWith` is total on every
arena. -/
def decodeWith (res : D → Option (SExp D)) (a : DenseArena D) (i : NodeId) : Option (SExp D) :=
  match a.nodes[i]? with
  | none => none
  | some .nil => some .nil
  | some (.sym k) => a.syms[k]?.map .sym
  | some (.int k) => a.ints[k]?.map .int
  | some (.str k) => a.strs[k]?.map .str
  | some (.importRef k) => a.imports[k]?.bind res
  | some (.cons x y) =>
    if _h : x < i ∧ y < i then
      match decodeWith res a x, decodeWith res a y with
      | some ex, some ey => some (.cons ex ey)
      | _, _ => none
    else none
termination_by i
decreasing_by all_goals first | exact _h.1 | exact _h.2

/-- **Local decoding**: imports stay unresolved references. -/
def decode (a : DenseArena D) (i : NodeId) : Option (SExp D) := a.decodeWith (fun d => some (.ref d)) i

end DenseArena

/-- `(l', k)`: `l'[k] = x`, reusing an existing entry of `l` or appending `x`. -/
def internIdx {α : Type} [DecidableEq α] (l : List α) (x : α) : List α × Nat :=
  if x ∈ l then (l, l.idxOf x) else (l ++ [x], l.length)

namespace DenseArena

variable {D : Type} [DecidableEq D]

/-- Hash-consing a node: its existing index, or a new last node. -/
def internNode (a : DenseArena D) (n : SyntaxNode) : DenseArena D × NodeId :=
  ({ a with nodes := (internIdx a.nodes n).1 }, (internIdx a.nodes n).2)

/-- **Interning an S-expression**, sharing every node and table entry already present. -/
def intern : DenseArena D → SExp D → DenseArena D × NodeId
  | a, .nil => a.internNode .nil
  | a, .sym s => { a with syms := (internIdx a.syms s).1 }.internNode (.sym (internIdx a.syms s).2)
  | a, .int n => { a with ints := (internIdx a.ints n).1 }.internNode (.int (internIdx a.ints n).2)
  | a, .str s => { a with strs := (internIdx a.strs s).1 }.internNode (.str (internIdx a.strs s).2)
  | a, .ref d =>
    { a with imports := (internIdx a.imports d).1 }.internNode (.importRef (internIdx a.imports d).2)
  | a, .cons x y =>
    let rx := a.intern x
    let ry := rx.1.intern y
    ry.1.internNode (.cons rx.2 ry.2)

end DenseArena

/-! ## Copying compaction -/

/-- **A forwarding map** of a copying collector: where a source node was copied, if it was. -/
abbrev FwdMap : Type := NodeId → Option NodeId

/-- `n'` is the copy of `n` along `fwd`: leaves are copied, `cons` children are forwarded. -/
def FwdNode (fwd : FwdMap) : SyntaxNode → SyntaxNode → Prop
  | .cons x y, .cons x' y' => fwd x = some x' ∧ fwd y = some y'
  | .cons _ _, _ => False
  | n, n' => n' = n

/-- The `cons` node at `p` has `c` as a child. -/
def DenseArena.Child {D : Type} (a : DenseArena D) (p c : NodeId) : Prop :=
  ∃ x y, a.nodes[p]? = some (.cons x y) ∧ (c = x ∨ c = y)

/-- Nodes reachable from the roots through `cons` children. -/
inductive Reachable {D : Type} (a : DenseArena D) (roots : List NodeId) : NodeId → Prop
  | root {r} : r ∈ roots → Reachable a roots r
  | child {p c} : Reachable a roots p → a.Child p c → Reachable a roots c

/-- **A copying-collector compaction** of `src` into `dst` along `fwd`, from `roots`:

* the tables are copied unchanged;
* exactly the reachable nodes are forwarded, each to a copy of itself (`FwdNode`);
* forwarding is strictly monotone, so topological order survives;
* the target is compact: every target node is the copy of a source node. -/
structure GcCompaction {D : Type} (src dst : DenseArena D) (roots : List NodeId) (fwd : FwdMap) :
    Prop where
  syms : dst.syms = src.syms
  ints : dst.ints = src.ints
  strs : dst.strs = src.strs
  imports : dst.imports = src.imports
  dom : ∀ i, (fwd i).isSome ↔ Reachable src roots i
  copy : ∀ i j, fwd i = some j →
    ∃ n n', src.nodes[i]? = some n ∧ dst.nodes[j]? = some n' ∧ FwdNode fwd n n'
  mono : ∀ i i' j j', fwd i = some j → fwd i' = some j' → i < i' → j < j'
  compact : ∀ j, j < dst.nodes.length → ∃ i, fwd i = some j

/-! ## Ordered maps (Prolly leaves) and their diff -/

/-- **An ordered map**: an association list, sorted by `OrdMap.Sorted`. -/
abbrev OrdMap (V : Type) : Type := List (Nat × V)

/-- One entry of a diff stream, as `Map::diff_iter` yields them. -/
inductive DiffEntry (V : Type) where
  | added (k : Nat) (v : V)
  | removed (k : Nat) (v : V)
  | modified (k : Nat) (old new : V)
  deriving DecidableEq, Repr

namespace OrdMap

variable {V : Type}

/-- Keys strictly increase. -/
def Sorted (m : OrdMap V) : Prop := m.Pairwise (fun p q => p.1 < q.1)

/-- The value under a key. -/
def lookup : OrdMap V → Nat → Option V
  | [], _ => none
  | (k', v) :: t, k => if k = k' then some v else lookup t k

/-- **The diff entry for a key**, given its values in the old and the new map. -/
def entryAt [DecidableEq V] (k : Nat) : Option V → Option V → Option (DiffEntry V)
  | none, none => none
  | some v, none => some (.removed k v)
  | none, some w => some (.added k w)
  | some v, some w => if v = w then none else some (.modified k v w)

/-- **The diff of two ordered maps** by a single merge, in key order. -/
def diff [DecidableEq V] : OrdMap V → OrdMap V → List (DiffEntry V)
  | [], r => r.map fun p => .added p.1 p.2
  | (k, v) :: l, [] => .removed k v :: diff l []
  | (k₁, v₁) :: l, (k₂, v₂) :: r =>
    if k₁ < k₂ then .removed k₁ v₁ :: diff l ((k₂, v₂) :: r)
    else if k₂ < k₁ then .added k₂ v₂ :: diff ((k₁, v₁) :: l) r
    else if v₁ = v₂ then diff l r else .modified k₁ v₁ v₂ :: diff l r
termination_by l r => l.length + r.length

end OrdMap

/-! ## Foreign imports over a content-addressed store -/

section Foreign

variable {D : Type}

/-- **Resolving an import digest** in a store of arenas: decode the stored arena at its top
node, resolving its own imports with one unit of fuel less. -/
def resolve (S : Store D (DenseArena D)) : Nat → D → Option (SExp D)
  | 0, _ => none
  | n + 1, d => (S d).bind fun b => b.decodeWith (resolve S n) b.top

/-- **Foreign-resolved decoding** of node `i` of `a` against the store `S`. -/
def decodeForeign (S : Store D (DenseArena D)) (fuel : Nat) (a : DenseArena D) (i : NodeId) :
    Option (SExp D) :=
  a.decodeWith (resolve S fuel) i

/-- **The import closure**: the digests `decodeForeign S fuel a` may look up. -/
def ImportClosure (S : Store D (DenseArena D)) : Nat → DenseArena D → D → Prop
  | 0, _, _ => False
  | n + 1, a, d => d ∈ a.imports ∨ ∃ d' ∈ a.imports, ∃ b, S d' = some b ∧ ImportClosure S n b d

end Foreign

/-! ## Proof actions, world checkpoints and certified epochs -/

/-- **The outcome of a proof action.** -/
inductive ProofActionOutcome where
  | accepted
  | rejected
  | missing
  | corrupt
  | gasExhausted
  deriving DecidableEq, Repr

/-- **A recorded proof action**: an arena, the node holding the proof, the import fuel, and
the digests it recorded as its dependency closure. -/
structure ProofAction (D : Type) where
  arena : DenseArena D
  root : NodeId
  fuel : Nat
  deps : List D

/-- The recorded dependencies cover everything decoding may consult in `S`. -/
def ProofAction.Recorded {D : Type} (S : Store D (DenseArena D)) (act : ProofAction D) : Prop :=
  ∀ d, ImportClosure S act.fuel act.arena d → d ∈ act.deps

/-- **Running a proof action** against a store, under the hash `h` and the kernel verdict
`check`: a missing dependency, then a dependency that fails its digest, then a decode that
fails (import fuel exhausted, or a malformed arena), then the verdict. -/
def runAction {D : Type} [DecidableEq D] (h : DenseArena D → D) (check : SExp D → Bool)
    (S : Store D (DenseArena D)) (act : ProofAction D) : ProofActionOutcome :=
  if ¬ act.deps.all (fun d => (S d).isSome) then .missing
  else if ¬ act.deps.all (fun d => (S d).all fun b => decide (h b = d)) then .corrupt
  else match decodeForeign S act.fuel act.arena act.root with
    | none => .gasExhausted
    | some e => if check e then .accepted else .rejected

/-- **A world checkpoint**: the root of the Prolly world at a level and epoch. -/
structure WorldCheckpoint (D : Type) where
  level : Nat
  epoch : Nat
  root : D
  deriving DecidableEq, Repr

/-- **A level epoch**: one of the eleven cumulative levels, and an epoch counter. -/
structure LevelEpoch where
  level : Nat
  epoch : Nat
  one_le : 1 ≤ level
  le_eleven : level ≤ 11
  deriving DecidableEq

/-- **A claim to promote the checker** from one level epoch to another, with the checkpoint it
installs and the outcome of the proof action behind it. -/
structure EpochPromotionClaim (D : Type) where
  source : LevelEpoch
  target : LevelEpoch
  checkpoint : WorldCheckpoint D
  outcome : ProofActionOutcome

/-- **A certified claim**: accepted, to the next level and epoch, installing a checkpoint of
that level. -/
def EpochPromotionClaim.Certified {D : Type} (c : EpochPromotionClaim D) : Prop :=
  c.outcome = .accepted ∧ c.target.level = c.source.level + 1 ∧
    c.target.epoch = c.source.epoch + 1 ∧ c.checkpoint.level = c.target.level

/-- **The authority state**: the checker's level epoch, the installed world, and the journal
of outcomes seen. -/
structure AuthorityState (D : Type) where
  checker : LevelEpoch
  world : WorldCheckpoint D
  journal : List ProofActionOutcome

/-- **An authority step** on a claim. A certified claim from the current level epoch promotes
the checker; a claim with any other outcome than `accepted` is only journalled. There is no
step for an accepted claim that is not a certified promotion from the current level epoch. -/
inductive AuthorityStep {D : Type} : AuthorityState D → EpochPromotionClaim D → AuthorityState D →
    Prop
  | promote {s : AuthorityState D} {c : EpochPromotionClaim D} :
      c.Certified → c.source = s.checker →
      AuthorityStep s c ⟨c.target, c.checkpoint, .accepted :: s.journal⟩
  | hold {s : AuthorityState D} {c : EpochPromotionClaim D} :
      c.outcome ≠ .accepted →
      AuthorityStep s c ⟨s.checker, s.world, c.outcome :: s.journal⟩

/-- **A run**: authority steps on a list of claims, in order. -/
inductive AuthorityRun {D : Type} : AuthorityState D → List (EpochPromotionClaim D) →
    AuthorityState D → Prop
  | nil {s : AuthorityState D} : AuthorityRun s [] s
  | cons {s s' s'' : AuthorityState D} {c : EpochPromotionClaim D}
      {cs : List (EpochPromotionClaim D)} :
      AuthorityStep s c s' → AuthorityRun s' cs s'' → AuthorityRun s (c :: cs) s''

/-- **A certified chain** from level `l` to level `m`: certified claims, each from the level
the previous one reached. -/
inductive CertifiedChain {D : Type} : Nat → Nat → List (EpochPromotionClaim D) → Prop
  | nil {l : Nat} : CertifiedChain l l []
  | cons {l m : Nat} {c : EpochPromotionClaim D} {cs : List (EpochPromotionClaim D)} :
      c.Certified → c.source.level = l → CertifiedChain (l + 1) m cs →
      CertifiedChain l m (c :: cs)

end Silmaril.Jitawa.Heap
