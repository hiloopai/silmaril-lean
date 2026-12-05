module

public import Mathlib.Logic.Relation

/-!
# Guarded Cerberus BMC pre-execution

This is a finite input-level slice of the pinned Cerberus driver at
[`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a).
It follows `backend/bmc/bmc_conc.ml`'s `bmc_action`, `preexec`, `guard_action`,
and `guard_preexec`, plus `backend/bmc/bmc_incremental.ml`'s guarded branch lowering
and `mk_preexec` partition at `initial_tid`.

An action keeps a stable symbolic ID while its guard is conjoined. Initial actions and
ordinary actions are stored separately. Raw `po`, `asw`, and dependency edges are lists
of ID pairs. Guarded relation use filters both endpoints at evaluation time. Visible
diagnostics apply a supplied visibility predicate after the same guard valuation.

The valuation is an explicit parameter. It is not a second SMT language. This topic
contains no Core generation, SSA, memory witness, Z3 model extraction, or CAT evaluator.
-/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.Preexec

abbrev ActionId := Nat
abbrev Guard (σ : Type) := σ → Bool
abbrev Edge := ActionId × ActionId
abbrev Edges := List Edge

inductive Polarity where
  | pos
  | neg
  deriving DecidableEq, Repr

structure Action (σ : Type) where
  id : ActionId
  polarity : Polarity
  guard : Guard σ
  label : String


structure PreexecDoc (σ : Type) where
  initialActions : List (Action σ)
  actions : List (Action σ)
  po : Edges
  asw : Edges
  addr : Edges
  data : Edges
  ctrl : Edges


variable {σ : Type}

def allActions (p : PreexecDoc σ) : List (Action σ) := p.initialActions ++ p.actions

def ids (p : PreexecDoc σ) : List ActionId := (allActions p).map Action.id

def idsUnique (p : PreexecDoc σ) : Prop := (ids p).Nodup

def guardAction (g : Guard σ) (a : Action σ) : Action σ :=
  { a with guard := fun v => g v && a.guard v }

def guardPreexec (g : Guard σ) (p : PreexecDoc σ) : PreexecDoc σ :=
  { p with actions := p.actions.map (guardAction g) }

def guardAnd (g h : Guard σ) : Guard σ := fun v => g v && h v

def activeB (p : PreexecDoc σ) (v : σ) (id : ActionId) : Bool :=
  (allActions p).any fun a => a.id == id && a.guard v

def rawB (es : Edges) (a b : ActionId) : Bool := es.contains (a, b)

def guardedB (p : PreexecDoc σ) (es : Edges) (v : σ) (a b : ActionId) : Bool :=
  activeB p v a && activeB p v b && rawB es a b

def visibleB (p : PreexecDoc σ) (v : σ) (visible : ActionId → Bool) : List ActionId :=
  (allActions p).filter (fun a => activeB p v a.id && visible a.id) |>.map Action.id

def diagnosticB (p : PreexecDoc σ) (es : Edges) (v : σ) (visible : ActionId → Bool) : Edges :=
  es.filter fun (a, b) =>
    activeB p v a && activeB p v b && visible a && visible b

/-! ## Pointwise declarative relations -/

def Active (p : PreexecDoc σ) (v : σ) (id : ActionId) : Prop :=
  ∃ a ∈ allActions p, a.id = id ∧ a.guard v = true

def Raw (es : Edges) (a b : ActionId) : Prop := (a, b) ∈ es

def Guarded (p : PreexecDoc σ) (es : Edges) (v : σ) (a b : ActionId) : Prop :=
  Active p v a ∧ Active p v b ∧ Raw es a b

def Visible (p : PreexecDoc σ) (es : Edges) (v : σ) (visible : ActionId → Prop)
    (a b : ActionId) : Prop :=
  Guarded p es v a b ∧ visible a ∧ visible b

def edgeHolds (p : PreexecDoc σ) (es : Edges) (v : σ) : ActionId → ActionId → Prop :=
  Guarded p es v



end Silmaril.Cerberus.Bmc.Preexec
