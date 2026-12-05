module

public import Silmaril.Cerberus.Bmc.CoreOccurrenceIds.Defs
public import Silmaril.Cerberus.Bmc.CoreDirectData.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreVariadic

open Core CoreAdapter CorePreexec Preexec

variable {σ a : Type} {M : MemoryModel}

/-- Self-delimiting child codes: `i` ones then a zero. Within a path their
length sums to at most the number of child slots in the source tree. -/
def pathBits : Path → Path
  | [] => []
  | i :: rest => List.replicate i 1 ++ 0 :: pathBits rest

/-- The fallback is unreachable: `pathBits` yields only binary digits. This ID
space is local to a procedure, without an arity bound or a global allocator. -/
def pathId (p : Path) : ActionId := (CoreOccurrenceIds.idOf (pathBits p)).getD 0

/-- A compositional body plan. The layout is parameterized by the current
ordinary thread and next fresh thread; the two are not action IDs. -/
structure Plan (σ : Type) where
  actions : List (Preexec.Action σ)
  order : OrderPlan
  layout : ThreadId → ThreadId → Layout
  slots : Nat

def Plan.empty : Plan σ := ⟨[], ⟨[], [], []⟩, fun _ n => ⟨[], [], n⟩, 0⟩

def Plan.action (act : Preexec.Action σ) : Plan σ :=
  ⟨[act], ⟨[act.id], if act.polarity == .pos then [act.id] else [], []⟩,
    fun t n => ⟨[(act.id, t)], [], n⟩, 0⟩

def Plan.sameThread (l r : Plan σ) (t n : ThreadId) : Layout :=
  let x := l.layout t n
  x.join (r.layout t x.next)

def Plan.branch (yes no : Guard σ) (l r : Plan σ) : Plan σ :=
  ⟨l.actions.map (guardAction yes) ++ r.actions.map (guardAction no),
    l.order.join r.order, l.sameThread r, l.slots + r.slots⟩

def Plan.sequenceSources (mode : SeqMode) (l : Plan σ) : List ActionId :=
  match mode with | .weak => l.order.positive | .strong => l.order.ids

/-- `none` means drop-continuation is identically false. A strong sequence
exposes all left IDs as effective-positive to its enclosing syntax, but it
never rewrites the syntax polarity in `actions`. -/
def Plan.seq (mode : SeqMode) (drop : Option (Guard σ)) (l r : Plan σ) : Plan σ :=
  let src := l.sequenceSources mode
  let right := match drop with
    | none => r.actions
    | some d => r.actions.map (guardAction fun v => !(d v))
  ⟨l.actions ++ right,
    ⟨l.order.ids ++ r.order.ids, src ++ r.order.positive,
      cross src r.order.ids ++ l.order.order ++ r.order.order⟩,
    l.sameThread r, l.slots + r.slots⟩

/-- Save the direct parent for all siblings; allocate a slot even for an
arm with no actions, and pass each child the supply left by its predecessors. -/
def schedule (parent next : ThreadId) : List (Plan σ) → Layout
  | [] => ⟨[], [], next⟩
  | p :: ps =>
    let x := p.layout next (next + 1)
    let rest := schedule parent x.next ps
    ⟨x.tags ++ rest.tags, (next, parent) :: (x.parents ++ rest.parents), rest.next⟩

inductive Schedules (parent : ThreadId) : ThreadId → List (Plan σ) → Layout → Prop where
  | nil (n : ThreadId) : Schedules parent n [] ⟨[], [], n⟩
  | cons {n : ThreadId} {p : Plan σ} {ps : List (Plan σ)} {x rest : Layout} :
      p.layout n (n + 1) = x → Schedules parent x.next ps rest →
      Schedules parent n (p :: ps) ⟨x.tags ++ rest.tags, (n, parent) :: (x.parents ++ rest.parents), rest.next⟩

def forkSlots (ps : List (Plan σ)) : Nat := (ps.map fun p => 1 + p.slots).sum

/-- Parallel order is arm concatenation only. Sons' effective polarities are
exported unchanged, including those promoted by nested strong sequences. -/
def Plan.par (ps : List (Plan σ)) : Plan σ :=
  let os := ps.map Plan.order
  ⟨ps.flatMap Plan.actions, ⟨os.flatMap OrderPlan.ids, os.flatMap OrderPlan.positive, os.flatMap OrderPlan.order⟩,
    fun t n => schedule t n ps, forkSlots ps⟩

def Plan.sourceInput (p : Plan σ) (deps : DependencyCandidates) : SourceInput σ :=
  let ts := p.layout 0 1
  { actions := p.actions
    initialThread := 0
    threadOf := fun id => ((ts.tags.lookup id).getD 0).succ
    parent := fun | 0 => none | t + 1 => (ts.parents.lookup t).map Nat.succ
    order := p.order.order
    deps := deps }

/-- Layout and order tables must enumerate the very same action list, and use
exactly a contiguous fresh interval for parent keys. -/
structure Plan.Lawful (p : Plan σ) : Prop where
  orderIds : p.order.ids = p.actions.map Preexec.Action.id
  tagIds : ∀ t n, (p.layout t n).tags.map Prod.fst = p.actions.map Preexec.Action.id
  next : ∀ t n, (p.layout t n).next = n + p.slots
  keys : ∀ t n, (p.layout t n).parents.map Prod.fst = List.range' n p.slots

/-- Exact access to a legacy binary body plan, without changing IDs, guards,
thread layout, or any list ordering. -/
def Plan.ofBinary (b : Body σ) : Plan σ := ⟨b.lowerActions, b.orderPlan, b.layout, b.freshCount⟩

abbrev E (M : MemoryModel) (a : Type) := Expr M a BaseType Sym
abbrev Row := Path × CoreActionMetadata.Entry
abbrev Occurrence (M : MemoryModel) (a : Type) := Path × PolarizedAction M a BaseType Sym

/-- On an admitted body, restrict only the arities representable by the
original `ScopedBody.Scope`, excluding named effectful sequences.
This is not an acceptance check. -/
def BinaryPar (e : E M a) : Prop :=
  match e with
  | .mk _ (.if_ _ x y) | .mk _ (.wseq (.mk _ (.base (none, _))) x y)
  | .mk _ (.sseq (.mk _ (.base (none, _))) x y) | .mk _ (.par [x, y]) =>
    BinaryPar x ∧ BinaryPar y
  | .mk _ (.let_ _ _ x) | .mk _ (.bound x) => BinaryPar x
  | .mk _ (.wseq _ _ _) | .mk _ (.sseq _ _ _) | .mk _ (.par _) => False
  | _ => True
termination_by structural e

mutual
/-- Static DFS leaves in the admitted syntax, including inactive branches.
Enumeration alone is not an acceptance check. -/
def occurrences (p : Path) (e : E M a) : List (Occurrence M a) :=
  match e with
  | .mk _ (.action act) => [(p, act)]
  | .mk _ (.if_ _ x y) | .mk _ (.wseq _ x y) | .mk _ (.sseq _ x y) =>
      occurrences (child p 0) x ++ occurrences (child p 1) y
  | .mk _ (.let_ _ _ x) | .mk _ (.bound x) => occurrences (child p 0) x
  | .mk _ (.par xs) => armOccurrences p 0 xs
  | _ => []
termination_by sizeOf e

def armOccurrences (p : Path) (i : Nat) (xs : List (E M a)) : List (Occurrence M a) :=
  match xs with
  | [] => []
  | x :: xs => occurrences (child p i) x ++ armOccurrences p (i+1) xs
termination_by sizeOf xs
end

structure Result (σ : Type) where
  plan : Plan σ
  rows : List Row

def Result.empty : Result σ := ⟨Plan.empty, []⟩

def Result.action (p : Path) (e : CoreActionMetadata.Entry) : Result σ :=
  ⟨Plan.action ⟨e.id, e.polarity, fun _ => true, e.leaf.label⟩, [(p, e)]⟩

def Result.seq (mode : SeqMode) (l r : Result σ) : Result σ :=
  ⟨Plan.seq mode none l.plan r.plan, l.rows ++ r.rows⟩

def Result.branch (g : Guard σ) (l r : Result σ) : Result σ :=
  ⟨Plan.branch g (fun v => !(g v)) l.plan r.plan, l.rows ++ r.rows⟩

def Result.par (rs : List (Result σ)) : Result σ := ⟨Plan.par (rs.map Result.plan), rs.flatMap Result.rows⟩

def signature (a : Preexec.Action σ) : ActionId × Preexec.Polarity := (a.id, a.polarity)

def signatures (rows : List Row) : List (ActionId × Preexec.Polarity) :=
  rows.map (CoreActionMetadata.Entry.signature ∘ Prod.snd)

abbrev RowMatches {m : MemoryModel} {ann : Type} :=
  CoreActionMetadata.RowMatches (M := m) (a := ann) (bty := BaseType) (sym := Sym) (some ∘ pathId)

structure Exact (p : Path) (e : E M a) (r : Result σ) : Prop where
  lawful : r.plan.Lawful
  aligned : signatures r.rows = r.plan.actions.map signature
  rows : List.Forall₂ RowMatches (occurrences p e) r.rows

mutual
/-- A syntax- and path-indexed receipt. No effectful result or continuation
input is supplied: every admitted expression has false drop-continuation. -/
inductive Lowers : CoreGuard.Bindings Sym σ → Path → E M a → Result σ → Prop where
  | pure {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann : List Annot} {pe : Pexpr M BaseType Sym} :
      Lowers ρ p (.mk ann (.pure pe)) .empty
  | action {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann : List Annot}
      {act : PolarizedAction M a BaseType Sym} {entry : CoreActionMetadata.Entry} :
      CoreActionMetadata.classify (pathId p) act = some entry →
      Lowers ρ p (.mk ann (.action act)) (.action p entry)
  | weak {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann pann : List Annot} {ty : BaseType}
      {x y : E M a} {l r : Result σ} :
      Lowers ρ (child p 0) x l → Lowers ρ (child p 1) y r →
      Lowers ρ p (.mk ann (.wseq (.mk pann (.base (none, ty))) x y)) (l.seq .weak r)
  | strong {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann pann : List Annot} {ty : BaseType}
      {x y : E M a} {l r : Result σ} :
      Lowers ρ (child p 0) x l → Lowers ρ (child p 1) y r →
      Lowers ρ p (.mk ann (.sseq (.mk pann (.base (none, ty))) x y)) (l.seq .strong r)
  | weakDirect {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann pann : List Annot} {s : Sym}
      {x y : E M a} {l r : Result σ} {inputs : CoreDirectData.InputKeys} :
      CoreDirectData.Link inputs s x y → Lowers ρ (child p 0) x l → Lowers ρ (child p 1) y r →
      Lowers ρ p (.mk ann (.wseq (.mk pann (.base (some s, .loaded .integer))) x y)) (l.seq .weak r)
  | strongDirect {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann pann : List Annot} {s : Sym}
      {x y : E M a} {l r : Result σ} {inputs : CoreDirectData.InputKeys} :
      CoreDirectData.Link inputs s x y → Lowers ρ (child p 0) x l → Lowers ρ (child p 1) y r →
      Lowers ρ p (.mk ann (.sseq (.mk pann (.base (some s, .loaded .integer))) x y)) (l.seq .strong r)
  | branch {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann : List Annot}
      {c : Pexpr M BaseType Sym} {x y : E M a} {l r : Result σ} {g : Guard σ} :
      CoreGuard.produce ρ c = some g → Lowers ρ (child p 0) x l → Lowers ρ (child p 1) y r →
      Lowers ρ p (.mk ann (.if_ c x y)) (Result.branch g l r)
  | let_ {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann pann : List Annot}
      {s : Sym} {rhs : Pexpr M BaseType Sym} {x : E M a} {r : Result σ} {g : Guard σ} :
      CoreGuard.produce ρ rhs = some g → Lowers (CoreLet.extend ρ s g) (child p 0) x r →
      Lowers ρ p (.mk ann (.let_ (.mk pann (.base (some s, .boolean))) rhs x)) r
  | bound {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann : List Annot} {x : E M a} {r : Result σ} :
      Lowers ρ (child p 0) x r → Lowers ρ p (.mk ann (.bound x)) r
  | par {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann : List Annot}
      {xs : List (E M a)} {rs : List (Result σ)} :
      2 ≤ xs.length → LowersArms ρ p 0 xs rs → Lowers ρ p (.mk ann (.par xs)) (.par rs)

/-- Enumerate the source list with its actual child indices, not a synthetic
binary bracket or a thread ID. -/
inductive LowersArms : CoreGuard.Bindings Sym σ → Path → Nat → List (E M a) → List (Result σ) → Prop where
  | nil {ρ : CoreGuard.Bindings Sym σ} {p : Path} {i : Nat} : LowersArms ρ p i [] []
  | cons {ρ : CoreGuard.Bindings Sym σ} {p : Path} {i : Nat} {x : E M a}
      {xs : List (E M a)} {r : Result σ} {rs : List (Result σ)} :
      Lowers ρ (child p i) x r → LowersArms ρ p (i + 1) xs rs → LowersArms ρ p i (x :: xs) (r :: rs)
end

mutual
/-- Internal plan/layout check, including every inactive branch. The stricter
entry point must also run the closed dependency walk. -/
def certifyWith (ρ : CoreGuard.Bindings Sym σ) (p : Path) (e : E M a)
    (direct : Option CoreDirectData.InputKeys) :
    Option {r : Result σ // Lowers ρ p e r} :=
  match e with
  | .mk _ (.pure _) => some ⟨.empty, .pure⟩
  | .mk _ (.action act) =>
    match h : CoreActionMetadata.classify (pathId p) act with
    | none => none
    | some entry => some ⟨.action p entry, .action h⟩
  | .mk _ (.wseq (.mk _ (.base (none, _))) x y) => do
    let l ← certifyWith ρ (child p 0) x direct
    let r ← certifyWith ρ (child p 1) y direct
    return ⟨l.val.seq .weak r.val, .weak l.property r.property⟩
  | .mk _ (.sseq (.mk _ (.base (none, _))) x y) => do
    let l ← certifyWith ρ (child p 0) x direct
    let r ← certifyWith ρ (child p 1) y direct
    return ⟨l.val.seq .strong r.val, .strong l.property r.property⟩
  | .mk _ (.wseq (.mk _ (.base (some s, .loaded .integer))) x y) => do
    let inputs ← direct
    if h : CoreDirectData.Link inputs s x y then
      let l ← certifyWith ρ (child p 0) x none
      let r ← certifyWith ρ (child p 1) y none
      return ⟨l.val.seq .weak r.val, .weakDirect h l.property r.property⟩
    else none
  | .mk _ (.sseq (.mk _ (.base (some s, .loaded .integer))) x y) => do
    let inputs ← direct
    if h : CoreDirectData.Link inputs s x y then
      let l ← certifyWith ρ (child p 0) x none
      let r ← certifyWith ρ (child p 1) y none
      return ⟨l.val.seq .strong r.val, .strongDirect h l.property r.property⟩
    else none
  | .mk _ (.if_ c x y) =>
    match h : CoreGuard.produce ρ c with
    | none => none
    | some g => do
      let l ← certifyWith ρ (child p 0) x direct
      let r ← certifyWith ρ (child p 1) y direct
      return ⟨.branch g l.val r.val, .branch h l.property r.property⟩
  | .mk _ (.let_ (.mk _ (.base (some s, .boolean))) rhs x) =>
    match h : CoreGuard.produce ρ rhs with
    | none => none
    | some g => do
      let r ← certifyWith (CoreLet.extend ρ s g) (child p 0) x direct
      return ⟨r.val, .let_ h r.property⟩
  | .mk _ (.bound x) => do
    let r ← certifyWith ρ (child p 0) x direct
    return ⟨r.val, .bound r.property⟩
  | .mk _ (.par xs) =>
    if h : 2 ≤ xs.length then do
      let rs ← certifyArmsWith ρ p 0 xs direct
      return ⟨.par rs.val, .par h rs.property⟩
    else none
  | _ => none
termination_by sizeOf e

def certifyArmsWith (ρ : CoreGuard.Bindings Sym σ) (p : Path) (i : Nat) (xs : List (E M a))
    (direct : Option CoreDirectData.InputKeys) : Option {rs : List (Result σ) // LowersArms ρ p i xs rs} :=
  match xs with
  | [] => some ⟨[], .nil⟩
  | x :: xs => do
    let r ← certifyWith ρ (child p i) x direct
    let rs ← certifyArmsWith ρ p (i+1) xs direct
    return ⟨r.val :: rs.val, .cons r.property rs.property⟩
termination_by sizeOf xs
end

abbrev certify (ρ : CoreGuard.Bindings Sym σ) (p : Path) (e : E M a) := certifyWith ρ p e none

abbrev certifyArms (ρ : CoreGuard.Bindings Sym σ) (p : Path) (i : Nat) (xs : List (E M a)) :=
  certifyArmsWith ρ p i xs none

/-- Dependency-free projection used by the legacy `generate` entry point. -/
def Result.preexec (r : Result σ) : Preexecution σ := (r.plan.sourceInput ⟨[], [], []⟩).build

abbrev Generated (σ : Type) := {r : Result σ // idsUnique r.preexec}

/-- The bounded body slice supplies no taint candidates or initial events. -/
def generate (ρ : CoreGuard.Bindings Sym σ) (e : E M a) : Option (Generated σ) := do
  let r ← certify ρ [] e
  if h : (ids r.val.preexec).Nodup then some ⟨r.val, h⟩ else none

def walkPair (env : CoreDirectData.Taints) (p : Path) (pat : Pattern Sym) (x y : E M a) :
    Option (CoreDirectData.Taints × Edges) := do
  let .mk _ (.base (some s, .loaded .integer)) := pat | none
  let src := pathId (child p 0)
  let dst := pathId (child p 1)
  let ⟨[], data, []⟩ ← CoreDirectData.sourcePair env s x y src dst | none
  return (CoreDirectData.bindLoad env s src, data)

abbrev BoolKeys := List (Digest × Nat)

/-- Reuse the guard grammar, admitting only symbols in the given lexical
scope. The dummy guards are discarded; `certifyWith` determines activity. -/
def guardScope (bs : BoolKeys) (rhs : Pexpr M BaseType Sym) : Bool :=
  (CoreGuard.produce (σ := Unit) (fun s => if s.key ∈ bs then some (fun _ => true) else none) rhs).isSome

def BoolClean (bs : BoolKeys) (env : CoreDirectData.Taints) : Prop :=
  ∀ k ∈ bs, env k = []

def clearTaint (env : CoreDirectData.Taints) (s : Sym) : CoreDirectData.Taints :=
  fun k => if k = s.key then [] else env k

/-- All potentially read keys must be clean, not merely the keys on the
selected pure-if arm. -/
def guardClean (bs : BoolKeys) (env : CoreDirectData.Taints) (rhs : Pexpr M BaseType Sym) : Bool :=
  guardScope (bs.filter (fun k => (env k).isEmpty)) rhs

mutual
/-- Walk the actual source tree, including inactive paths. Boolean lets
write empty RHS taint and add a lexical key only for their child. The taint
state itself is threaded in static order, including across branches. -/
def walkDirectAt (bs : BoolKeys) (env : CoreDirectData.Taints) (p : Path) (e : E M a) :
    Option (CoreDirectData.Taints × Edges) :=
  match e with
  | .mk _ (.pure (.mk _ .unit (.val .unit)))
  | .mk _ (.action (.mk _ (.mk _ _ (.fence _)))) => some (env, [])
  | .mk _ (.wseq (.mk _ (.base (none, _))) x y)
  | .mk _ (.sseq (.mk _ (.base (none, _))) x y) => do
    let (next, l) ← walkDirectAt bs env (child p 0) x
    let (last, r) ← walkDirectAt bs next (child p 1) y
    return (last, l ++ r)
  | .mk _ (.wseq pat x y) | .mk _ (.sseq pat x y) => walkPair env p pat x y
  | .mk _ (.if_ c x y) =>
    if guardClean bs env c then do
      let (next, l) ← walkDirectAt bs env (child p 0) x
      let (last, r) ← walkDirectAt bs next (child p 1) y
      return (last, l ++ r)
    else none
  | .mk _ (.let_ (.mk _ (.base (some s, .boolean))) rhs x) =>
    if guardClean bs env rhs then walkDirectAt (s.key :: bs) (clearTaint env s) (child p 0) x else none
  | .mk _ (.bound x) => walkDirectAt bs env (child p 0) x
  | .mk _ (.par xs) => walkDirectArmsAt bs env p 0 xs
  | _ => none
termination_by sizeOf e

def walkDirectArmsAt (bs : BoolKeys) (env : CoreDirectData.Taints) (p : Path) (i : Nat) (xs : List (E M a)) :
    Option (CoreDirectData.Taints × Edges) :=
  match xs with
  | [] => some (env, [])
  | x :: xs => do
    let (next, l) ← walkDirectAt bs env (child p i) x
    let (last, r) ← walkDirectArmsAt bs next p (i+1) xs
    return (last, l ++ r)
termination_by sizeOf xs
end

abbrev walkDirect (env : CoreDirectData.Taints) := walkDirectAt (M := M) (a := a) [] env
abbrev walkDirectArms (env : CoreDirectData.Taints) := walkDirectArmsAt (M := M) (a := a) [] env

mutual
/-- An independent derivation of the closed source-taint fragment. Pair
candidates follow the source traversal, before polarity or activity filters. -/
inductive ClosedAt (inputs : CoreDirectData.InputKeys) : BoolKeys → Path → E M a → Edges → Prop where
  | unit {bs : BoolKeys} {p : Path} {ann pann : List Annot} :
      ClosedAt inputs bs p (.mk ann (.pure (.mk pann .unit (.val .unit)))) []
  | fence {bs : BoolKeys} {p : Path} {ann : List Annot} {loc : Loc} {tag : a}
      {pol : Core.Polarity} {mo : MemoryOrder} :
      ClosedAt inputs bs p (.mk ann (.action (.mk pol (.mk loc tag (.fence mo))))) []
  | discard {bs : BoolKeys} {p : Path} {ann pann : List Annot} {ty : BaseType} {x y : E M a} {l r : Edges}
      (mode : SeqMode) :
      ClosedAt inputs bs (child p 0) x l → ClosedAt inputs bs (child p 1) y r →
      ClosedAt inputs bs p (.mk ann (CoreDirectData.seqNode mode (.mk pann (.base (none, ty))) x y)) (l ++ r)
  | pair {bs : BoolKeys} {p : Path} {ann pann : List Annot} {s : Sym} {x y : E M a} (mode : SeqMode) :
      CoreDirectData.Link inputs s x y → s.key ∉ bs →
      ClosedAt inputs bs p (.mk ann (CoreDirectData.seqNode mode (.mk pann (.base (some s, .loaded .integer))) x y))
        [(pathId (child p 0), pathId (child p 1))]
  | branch {bs : BoolKeys} {p : Path} {ann : List Annot} {c : Pexpr M BaseType Sym} {x y : E M a} {l r : Edges} :
      guardScope bs c = true → ClosedAt inputs bs (child p 0) x l → ClosedAt inputs bs (child p 1) y r →
      ClosedAt inputs bs p (.mk ann (.if_ c x y)) (l ++ r)
  | let_ {bs : BoolKeys} {p : Path} {ann pann : List Annot} {s : Sym} {rhs : Pexpr M BaseType Sym}
      {x : E M a} {ds : Edges} :
      inputs s.key = false → guardScope bs rhs = true → ClosedAt inputs (s.key :: bs) (child p 0) x ds →
      ClosedAt inputs bs p (.mk ann (.let_ (.mk pann (.base (some s, .boolean))) rhs x)) ds
  | bound {bs : BoolKeys} {p : Path} {ann : List Annot} {x : E M a} {ds : Edges} :
      ClosedAt inputs bs (child p 0) x ds → ClosedAt inputs bs p (.mk ann (.bound x)) ds
  | par {bs : BoolKeys} {p : Path} {ann : List Annot} {xs : List (E M a)} {ds : Edges} :
      2 ≤ xs.length → ClosedArmsAt inputs bs p 0 xs ds → ClosedAt inputs bs p (.mk ann (.par xs)) ds

inductive ClosedArmsAt (inputs : CoreDirectData.InputKeys) : BoolKeys → Path → Nat → List (E M a) → Edges → Prop where
  | nil {bs : BoolKeys} {p : Path} {i : Nat} : ClosedArmsAt inputs bs p i [] []
  | cons {bs : BoolKeys} {p : Path} {i : Nat} {x : E M a} {xs : List (E M a)} {l r : Edges} :
      ClosedAt inputs bs (child p i) x l → ClosedArmsAt inputs bs p (i + 1) xs r →
      ClosedArmsAt inputs bs p i (x :: xs) (l ++ r)
end

abbrev Closed (inputs : CoreDirectData.InputKeys) := ClosedAt (M := M) (a := a) inputs []
abbrev ClosedArms (inputs : CoreDirectData.InputKeys) := ClosedArmsAt (M := M) (a := a) inputs []

mutual
/-- Produce the structural receipt; this check does not run or assume a
particular source taint table. -/
def certifyClosedAt (inputs : CoreDirectData.InputKeys) (bs : BoolKeys) (p : Path) (e : E M a) :
    Option {ds : Edges // ClosedAt inputs bs p e ds} :=
  match e with
  | .mk _ (.pure (.mk _ .unit (.val .unit))) => some ⟨[], .unit⟩
  | .mk _ (.action (.mk _ (.mk _ _ (.fence _)))) => some ⟨[], .fence⟩
  | .mk _ (.wseq (.mk _ (.base (none, _))) x y) => do
    let l ← certifyClosedAt inputs bs (child p 0) x
    let r ← certifyClosedAt inputs bs (child p 1) y
    return ⟨l.val ++ r.val, .discard .weak l.property r.property⟩
  | .mk _ (.sseq (.mk _ (.base (none, _))) x y) => do
    let l ← certifyClosedAt inputs bs (child p 0) x
    let r ← certifyClosedAt inputs bs (child p 1) y
    return ⟨l.val ++ r.val, .discard .strong l.property r.property⟩
  | .mk _ (.wseq (.mk _ (.base (some s, .loaded .integer))) x y) =>
    if h : CoreDirectData.Link inputs s x y ∧ s.key ∉ bs then
      some ⟨[(pathId (child p 0), pathId (child p 1))], .pair .weak h.1 h.2⟩
    else none
  | .mk _ (.sseq (.mk _ (.base (some s, .loaded .integer))) x y) =>
    if h : CoreDirectData.Link inputs s x y ∧ s.key ∉ bs then
      some ⟨[(pathId (child p 0), pathId (child p 1))], .pair .strong h.1 h.2⟩
    else none
  | .mk _ (.if_ c x y) =>
    if h : guardScope bs c then do
      let l ← certifyClosedAt inputs bs (child p 0) x
      let r ← certifyClosedAt inputs bs (child p 1) y
      return ⟨l.val ++ r.val, .branch h l.property r.property⟩
    else none
  | .mk _ (.let_ (.mk _ (.base (some s, .boolean))) rhs x) =>
    if h : inputs s.key = false ∧ guardScope bs rhs = true then do
      let t ← certifyClosedAt inputs (s.key :: bs) (child p 0) x
      return ⟨t.val, .let_ h.1 h.2 t.property⟩
    else none
  | .mk _ (.bound x) => do
    let t ← certifyClosedAt inputs bs (child p 0) x
    return ⟨t.val, .bound t.property⟩
  | .mk _ (.par xs) =>
    if h : 2 ≤ xs.length then do
      let t ← certifyClosedArmsAt inputs bs p 0 xs
      return ⟨t.val, .par h t.property⟩
    else none
  | _ => none
termination_by sizeOf e

def certifyClosedArmsAt (inputs : CoreDirectData.InputKeys) (bs : BoolKeys) (p : Path) (i : Nat) (xs : List (E M a)) :
    Option {ds : Edges // ClosedArmsAt inputs bs p i xs ds} :=
  match xs with
  | [] => some ⟨[], .nil⟩
  | x :: xs => do
    let l ← certifyClosedAt inputs bs (child p i) x
    let r ← certifyClosedArmsAt inputs bs p (i + 1) xs
    return ⟨l.val ++ r.val, .cons l.property r.property⟩
termination_by sizeOf xs
end

abbrev certifyClosed (inputs : CoreDirectData.InputKeys) := certifyClosedAt (M := M) (a := a) inputs []
abbrev certifyClosedArms (inputs : CoreDirectData.InputKeys) := certifyClosedArmsAt (M := M) (a := a) inputs []

structure DirectResult (σ : Type) where
  body : Result σ
  data : Edges

def DirectResult.preexec (r : DirectResult σ) : Preexecution σ :=
  (r.body.plan.sourceInput (CoreDirectData.candidates r.data)).build

abbrev DirectGenerated (σ : Type) := {r : DirectResult σ // idsUnique r.preexec}

/-- Strict profile of the same variadic lowerer. Inputs mark source-clean
pointer keys, not edges, addresses, or values. No other operands may consume
load taint. The regular entry point continues to reject named sequences. -/
def generateDirect (inputs : CoreDirectData.InputKeys) (e : E M a) : Option (DirectGenerated σ) := do
  let ds ← certifyClosed inputs [] e
  let r ← certifyWith (fun _ => none) [] e (some inputs)
  let out : DirectResult σ := ⟨r.val, ds.val⟩
  if h : (ids out.preexec).Nodup then some ⟨out, h⟩ else none

/-- Two independent observations per vertex. `none` does not denote an
integer (e.g. no supplied specified scalar result/payload). Integer range
and defined execution are separate obligations, not encoded by `Int`. -/
structure ScalarValues (n : Nat) where
  readResult : Fin n → Option Int
  storePayload : Fin n → Option Int

/-- The store's guard triggers the operand obligation. A store cannot use an
inactive source load or an absent/unspecified scalar. This is not RF. -/
def ScalarValues.checkCopy {n : Nat} (values : ScalarValues n) (active : Fin n → Bool)
    (pair : Fin n × Fin n) : Bool :=
  if active pair.2 then
    active pair.1 && (match values.readResult pair.1, values.storePayload pair.2 with
      | some x, some y => x == y
      | _, _ => false)
  else true

def ScalarValues.checkCopies {n : Nat} (values : ScalarValues n) (active : Fin n → Bool)
    (pairs : List (Fin n × Fin n)) : Bool :=
  pairs.all (values.checkCopy active)

/-- Store-active projection of the specified scalar copy obligation. -/
def ScalarValues.Copies {n : Nat} (values : ScalarValues n) (active : Fin n → Bool)
    (pairs : List (Fin n × Fin n)) : Prop :=
  ∀ pair ∈ pairs, active pair.2 = true → active pair.1 = true ∧
    ∃ z, values.readResult pair.1 = some z ∧ values.storePayload pair.2 = some z

open PreexecCat in
/-- Static evidence at the index of each endpoint. -/
structure CopyEnds (m : CoreActionMetadata.Generated σ) (pair : ActionId × ActionId) : Prop where
  loadMem : pair.1 ∈ ids m.preexec
  storeMem : pair.2 ∈ ids m.preexec
  loadKind : (m.entry (actionIndex m.preexec pair.1 loadMem)).form.kind = .load
  storeKind : (m.entry (actionIndex m.preexec pair.2 storeMem)).form.kind = .store

open PreexecCat in
def copyIndex (m : CoreActionMetadata.Generated σ) (raw : Edges)
    (h : ∀ pair ∈ raw, CopyEnds m pair) : List (Vertex m.preexec × Vertex m.preexec) :=
  raw.attach.map fun x =>
    (actionIndex m.preexec x.val.1 (h x.val x.property).loadMem,
      actionIndex m.preexec x.val.2 (h x.val x.property).storeMem)

open PreexecCat in
/-- Ordered reindexing of raw motif pairs, with kinds from the existing
occurrence metadata in the actual finite Preexec carrier. -/
structure CopyTable (m : CoreActionMetadata.Generated σ) (raw : Edges) where
  pairs : List (Vertex m.preexec × Vertex m.preexec)
  exactIds : pairs.map (fun (l, r) => (actionId m.preexec l, actionId m.preexec r)) = raw
  kinds : ∀ (pair : Vertex m.preexec × Vertex m.preexec), pair ∈ pairs →
    (m.entry pair.1).form.kind = .load ∧ (m.entry pair.2).form.kind = .store

open PreexecCat in
/-- Check only this receipt's copies, at the supplied guard valuation. The
receipt is built from raw motifs, not from `preexec.data`. -/
def CopyTable.check {m : CoreActionMetadata.Generated σ} {raw : Edges} (table : CopyTable m raw)
    (v : σ) (values : ScalarValues (ids m.preexec).length) : Bool :=
  values.checkCopies (fun i => activeB m.preexec v (actionId m.preexec i)) table.pairs

end Silmaril.Cerberus.Bmc.CoreVariadic
