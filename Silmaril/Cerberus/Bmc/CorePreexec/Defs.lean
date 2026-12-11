module

public import Silmaril.Cerberus.Bmc.Preexec.Source.Defs

/-! Finite post-inlining/post-SSA Core body fragment for guarded pre-execution.
The source constructor correspondence and supplied lowering facts are in
`docs/projects/compilers/cerberus-bmc-core-preexec.md`. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CorePreexec

open Preexec

inductive SeqMode where
  | weak | strong
  deriving DecidableEq, Repr

/-- Syntax-directed input after leaf lowering and collection of branch/continuation
facts. `par` is the two-child case of Core `Epar`. -/
inductive Body (σ : Type) where
  | pure
  | action (leaf : Action σ)
  | branch (thenGuard elseGuard : Guard σ) (left right : Body σ)
  | seq (mode : SeqMode) (dropLeftContinuation : Guard σ) (left right : Body σ)
  | par (left right : Body σ)

variable {σ : Type}

/-- The returned action list preserves leaf polarity. `do_po_e`'s promoted
polarities are only consulted in `orderPlan`. -/
def Body.lowerActions : Body σ → List (Action σ)
  | .pure => []
  | .action a => [a]
  | .branch g h l r => l.lowerActions.map (guardAction g) ++ r.lowerActions.map (guardAction h)
  | .seq _ drop l r => l.lowerActions ++ r.lowerActions.map (guardAction fun v => !(drop v))
  | .par l r => l.lowerActions ++ r.lowerActions

structure OrderPlan where
  ids : List ActionId
  positive : List ActionId
  order : Edges

/-- Cross products preserve direction and do not inspect guard valuations. -/
def cross (xs ys : List ActionId) : Edges := xs.flatMap fun a => ys.map fun b => (a, b)

def OrderPlan.join (l r : OrderPlan) : OrderPlan :=
  ⟨l.ids ++ r.ids, l.positive ++ r.positive, l.order ++ r.order⟩

def Body.orderPlan : Body σ → OrderPlan
  | .pure => ⟨[], [], []⟩
  | .action a => ⟨[a.id], if a.polarity == .pos then [a.id] else [], []⟩
  | .branch _ _ l r | .par l r => l.orderPlan.join r.orderPlan
  | .seq mode _ l r =>
    let x := l.orderPlan
    let y := r.orderPlan
    let sources := match mode with | .weak => x.positive | .strong => x.ids
    ⟨x.ids ++ y.ids, sources ++ y.positive, cross sources y.ids ++ x.order ++ y.order⟩

structure Layout where
  tags : List (ActionId × ThreadId)
  parents : List (ThreadId × ThreadId)
  next : ThreadId

def Layout.join (l r : Layout) : Layout := ⟨l.tags ++ r.tags, l.parents ++ r.parents, r.next⟩

/-- Each parallel child gets a new thread before its subtree consumes the rest
of the supply; non-parallel nodes leave the current thread unchanged. -/
def Body.layout : Body σ → ThreadId → ThreadId → Layout
  | .pure, _, next => ⟨[], [], next⟩
  | .action a, t, next => ⟨[(a.id, t)], [], next⟩
  | .branch _ _ l r, t, next | .seq _ _ l r, t, next =>
    let x := l.layout t next
    x.join (r.layout t x.next)
  | .par l r, t, next =>
    let x := l.layout next (next + 1)
    let y := r.layout x.next (x.next + 1)
    ⟨x.tags ++ y.tags, ((next, t) :: x.parents) ++ ((x.next, t) :: y.parents), y.next⟩

/-- Number of child slots in the finite syntax, irrespective of guards. -/
def Body.freshCount : Body σ → Nat
  | .pure | .action _ => 0
  | .branch _ _ l r | .seq _ _ l r => l.freshCount + r.freshCount
  | .par l r => (1 + l.freshCount) + (1 + r.freshCount)

/-- Layout uses the source ordinary root/supply 0/1, then shifts ordinary
threads by one to reserve 0 for `initial_tid`. Taint candidates are inputs. -/
def Body.sourceInput (e : Body σ) (deps : DependencyCandidates) : SourceInput σ :=
  let ts := e.layout 0 1
  { actions := e.lowerActions
    initialThread := 0
    threadOf := fun id => ((ts.tags.lookup id).getD 0).succ
    parent := fun
      | 0 => none
      | t + 1 => (ts.parents.lookup t).map Nat.succ
    order := e.orderPlan.order
    deps := deps }

/-- Reject duplicate supplied leaf IDs rather than treating source action-map
overwrite as scoping. There is no implicit new allocation of those IDs. -/
def generate (e : Body σ) (deps : DependencyCandidates) : Option (Preexecution σ) :=
  let p := (e.sourceInput deps).build
  if (ids p).Nodup then some p else none

/-! ## Pointwise specification, independent of list construction -/

def Body.Present : Body σ → ActionId → Prop
  | .pure, _ => False
  | .action a, i => i = a.id
  | .branch _ _ l r, i | .seq _ _ l r, i | .par l r, i => l.Present i ∨ r.Present i

def Body.Positive : Body σ → ActionId → Prop
  | .pure, _ => False
  | .action a, i => a.polarity = .pos ∧ i = a.id
  | .seq .strong _ l r, i => l.Present i ∨ r.Positive i
  | .branch _ _ l r, i | .seq .weak _ l r, i | .par l r, i => l.Positive i ∨ r.Positive i

def Body.ActiveAt : Body σ → σ → ActionId → Prop
  | .pure, _, _ => False
  | .action a, v, i => a.id = i ∧ a.guard v = true
  | .branch g h l r, v, i => (g v = true ∧ l.ActiveAt v i) ∨ (h v = true ∧ r.ActiveAt v i)
  | .seq _ drop l r, v, i => l.ActiveAt v i ∨ (drop v = false ∧ r.ActiveAt v i)
  | .par l r, v, i => l.ActiveAt v i ∨ r.ActiveAt v i

def Body.Before : Body σ → ActionId → ActionId → Prop
  | .pure, _, _ | .action _, _, _ => False
  | .branch _ _ l r, i, j | .par l r, i, j => l.Before i j ∨ r.Before i j
  | .seq .weak _ l r, i, j => (l.Positive i ∧ r.Present j) ∨ l.Before i j ∨ r.Before i j
  | .seq .strong _ l r, i, j => (l.Present i ∧ r.Present j) ∨ l.Before i j ∨ r.Before i j

end Silmaril.Cerberus.Bmc.CorePreexec
