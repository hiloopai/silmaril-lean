module

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph

/-- Context and block identifiers are interned. Origin and generation distinguish objects. -/
structure Node where
  origin : Nat
  addr : Nat
  size : Nat
  ctx : Nat := 0
  ins : List Nat := []
  fn : Nat := 0
  block : Nat := 0
  thumb : Bool := false
  sim : Bool := false
  generation : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev Key := Nat × Nat
def Node.key (n : Node) : Key := (n.addr + n.size, n.ctx)

/-- Ordered dictionaries with unique keys. Replacement preserves insertion order. -/
abbrev Dict (α β : Type) := List (α × β)

def get [DecidableEq α] (xs : Dict α β) (k : α) : Option β :=
  (xs.find? fun x => x.1 = k).map Prod.snd

def put [DecidableEq α] (xs : Dict α β) (k : α) (v : β) : Dict α β :=
  match xs with
  | [] => [(k,v)]
  | x :: rest => if x.1 = k then (k,v) :: rest else x :: put rest k v

def eraseKey [DecidableEq α] (xs : Dict α β) (k : α) :=
  xs.filter fun x => x.1 ≠ k

def includeOnce [DecidableEq α] (xs : List α) (v : α) :=
  if v ∈ xs then xs else xs ++ [v]

/-- Outer none means absent, inner none means Python None. Extra attributes are opaque. -/
structure Label where
  ins : Option (Option Nat) := none
  kind : Option String := none
  extra : Dict String String := []
  deriving Repr, DecidableEq

def Label.update (old new : Label) : Label :=
  ⟨new.ins <|> old.ins, new.kind <|> old.kind,
    new.extra.foldl (fun d x => put d x.1 x.2) old.extra⟩

structure CFG where
  nodes : List Node
  edges : Dict (Node × Node) Label := []
  tables : Dict Nat Nat := []
  jumps : Dict Nat Nat := []
  replacements : List (Node × Node) := []
  normalized : Bool := false
  deriving Repr

def add (g : CFG) (a b : Node) (l : Label) : CFG :=
  let old := (get g.edges (a,b)).getD {}
  { g with nodes := includeOnce (includeOnce g.nodes a) b,
           edges := put g.edges (a,b) (old.update l) }

def boring (p : Node) : Label :=
  { kind := some "Ijk_Boring", ins := some (some (p.ins.getLast?.getD p.addr)) }

def migrate (g : CFG) (s n p d : Node) (l : Label) : CFG :=
  if (l.ins.join.any (· < s.addr)) || (get g.edges (s,d)).isSome then g
  else add g s (if d = n then p else d) l

/-- Snapshot both directions before mutation. Test adjacency before redirecting a loop. -/
def rewire (g : CFG) (s n p : Node) (others : List Node) : CFG :=
  let out := g.edges.foldl (fun h ((a,b),l) =>
    if a = n then migrate h s n p b l else h) g
  let cut := { out with
    nodes := out.nodes.filter (· ≠ n)
    edges := out.edges.filter fun e => e.1.1 ≠ n ∧ e.1.2 ≠ n
    replacements := out.replacements ++ [(n,p)] }
  let incoming := g.edges.foldl (fun h ((a,b),l) =>
    if b = n ∧ a ∉ others then add h a p l else h) cut
  add incoming p s (boring p)

/-- Payload identities are opaque. The dictionary key also represents the object's addr. -/
def relocate (d : Dict Nat Nat) (s : Node) (others : List Node) :=
  match get d s.addr <|> others.findSome? (fun n => get d n.addr) with
  | none => d
  | some v => others.foldl (fun m (n : Node) => eraseKey m n.addr) (put d s.addr v)

inductive Tag | fast | emulated | unknown deriving DecidableEq
inductive Failure | indexError | valueError | exhausted deriving Repr, DecidableEq

def marks (lo hi : Nat) : List Nat → List Nat → Except Failure (List Nat)
  | [], acc => .ok acc.reverse
  | i :: rest, acc =>
    if lo ≤ i ∧ i < hi then marks lo hi rest (i :: acc)
    else if i > hi then
      match acc with
      | [] => .error .indexError
      | _ :: tail => .ok tail.reverse
    else .ok acc.reverse

structure Work where
  cfg : CFG
  small : Dict Key Node := []
  groups : Dict Key (List Node) := []

def enqueue (w : Work) (k : Key) (a b : Node) : Work :=
  let xs := (get w.groups k).getD []
  { w with groups := put w.groups k (includeOnce (includeOnce xs a) b) }

def init (g : CFG) : Work := Id.run do
  let mut w : Work := { cfg := g }
  for n in g.nodes do
    if !n.sim then
      match get w.small n.key with
      | none => w := { w with small := put w.small n.key n }
      | some a => w := enqueue w n.key a n
  return { w with small := w.small.filter fun x => (get w.groups x.1).isNone }

def real (arm : Bool) (a : Nat) := if arm then a - a % 2 else a

def fresh (n : Node) (size ctx : Nat) (ins : List Nat) : Node :=
  { n with size, ctx, ins, generation := n.generation + 1, sim := false }

def split (tag : Tag) (arm : Bool) (ctx : Nat) (s : Node) (others : List Node)
    (w : Work) (n : Node) : Except Failure Work := do
  let size := real arm s.addr - real arm n.addr
  if size = 0 then return w
  let k := (n.addr + size, n.ctx)
  let candidates := (get w.groups k).getD [] ++ (get w.small k).toList
  let (p, w) ← match candidates.find? (fun a => a.addr = n.addr) with
    | some p => pure (p,w)
    | none => do
      let ins ← marks n.addr k.1 n.ins []
      if tag = .unknown then throw .valueError
      let p := fresh n size (if tag = .fast then 0 else ctx) ins
      let w := match get w.small k with
        | some a => enqueue w k a p
        | none => { w with small := put w.small k p }
      pure (p,w)
  if s ∉ w.cfg.nodes then return w
  return { w with cfg := rewire w.cfg s n p others }

/-- Both pops are unconditional after the unequal-key test, even for chains. -/
def overlap (ctx : Nat) (w : Work) (pair : Node × Node) : Work :=
  let (a,b) := pair
  let ka := (a.key.1,ctx)
  let kb := (b.key.1,ctx)
  if a.addr ≤ b.addr ∧ b.addr < a.key.1 ∧ ka ≠ kb then
    let next := if (get w.small ka).isSome && (get w.small kb).isSome then
      enqueue w ka a b else w
    { next with small := eraseKey (eraseKey w.small ka) kb }
  else w

/-- Stable insertion sort, structurally recursive for kernel reduction. -/
def insertBy (le : Node → Node → Bool) (a : Node) : List Node → List Node
  | [] => [a]
  | b :: bs => if le a b then a :: b :: bs else b :: insertBy le a bs

def sortedBy (ns : List Node) (le : Node → Node → Bool) :=
  ns.foldr (insertBy le) []

def fallback (w : Work) : Work :=
  let contexts := (w.small.map fun x => x.1.2).eraseDups
  contexts.foldl (fun acc ctx =>
    let ns := (w.small.filter fun x => x.1.2 = ctx).map Prod.snd
    let sorted := sortedBy ns fun a b => a.addr ≤ b.addr
    (sorted.zip (sorted.drop 1)).foldl (overlap ctx) acc) w

/-- The fallback retains the original dictionary key even if the suffix ends elsewhere. -/
def run (tag : Tag) (arm : Bool) (fuel : Nat) (w : Work) : Except Failure CFG := do
  if w.groups.isEmpty then return { w.cfg with normalized := true }
  match fuel with
  | 0 => throw .exhausted
  | fuel+1 =>
    let some (k,ns) := w.groups.find? (fun x => x.2.length > 1) | throw .exhausted
    let s :: others := sortedBy ns (fun a b => a.addr ≥ b.addr) | throw .exhausted
    let w ← others.foldlM (split tag arm k.2 s others) w
    let g := { w.cfg with tables := relocate w.cfg.tables s others,
                          jumps := relocate w.cfg.jumps s others }
    let w := { cfg := g, groups := eraseKey w.groups k, small := put w.small k s : Work }
    run tag arm fuel (if w.groups.isEmpty then fallback w else w)

def normalize (g : CFG) (fuel : Nat) (tag := Tag.emulated) (arm := false) :=
  run tag arm fuel (init g)

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph
