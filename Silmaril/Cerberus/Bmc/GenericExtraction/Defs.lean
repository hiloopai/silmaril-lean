module

public import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs

/-! ID-level projection of the pinned `GenericModel.extract_execution` on a
checked concrete generic RC11 candidate. No evaluated payloads or solver terms. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GenericExtraction

open Cat ConcreteRC11 Preexec PreexecCat

structure BlockingFootprint where
  guardTrue : List ActionId
  rfTrue : Edges
  coTrue : Edges
  deriving DecidableEq, Repr

structure ActionView where
  id : ActionId
  thread : Nat
  form : Form
  deriving DecidableEq, Repr

structure PreexecView where
  actions : List ActionView
  threads : List Nat
  sb : Edges
  asw : Edges
  deriving DecidableEq, Repr

structure WitnessView where
  rf : Edges
  mo : Edges
  sc : Edges
  deriving DecidableEq, Repr

/-- Lists enumerate finite membership in Lean order, not OCaml action-map order. -/
structure ExecutionView where
  blocking : BlockingFootprint
  preexec : PreexecView
  witness : WitnessView
  derived : List (Output × Edges)
  ub : List (String × Edges)
  raceFree : Bool

inductive Outcome where
  | partitionMismatch
  | witnessRejected
  | inconsistent
  | execution (view : ExecutionView)

variable {σ : Type} {n : Nat}

/-- Use the source display filter for blocking, but do not hide the initial thread.
`observe` on this view still tests activity at both endpoints. -/
def blockingEnv (c : Candidate n) (display : Bool) (η : Env n) : Env n :=
  { η with visible := fun a => (c.event a).form.showInReport display }

/-- Positive blocking pairs before transporting their indices to action IDs. -/
def blockingPairs (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) (r : BaseRel) : List (Vertex p × Vertex p) :=
  let η := blockingEnv c display (c.envForRC11 p v display)
  η.observe (η.baseRel r)

def blockingRelation (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) (r : BaseRel) : Edges :=
  projectEdges p (blockingPairs p v c display r)

def footprint (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) : BlockingFootprint :=
  let η := blockingEnv c display (c.envForRC11 p v display)
  { guardTrue := ((vertices (ids p).length).filter fun a => η.active a && η.visible a).map (actionId p)
    rfTrue := blockingRelation p v c display .rf
    coTrue := blockingRelation p v c display .co }

/-- The normal RC11 observation mask additionally removes initial endpoints. -/
def reportRelation (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) (r : BaseRel) : Edges :=
  let η := c.envForRC11 p v display
  projectEdges p (η.observe (η.baseRel r))

/-- The generic report's visible rows with their checked carrier indices. -/
def projectedIndexedActions (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) : List (Vertex p × ActionView) :=
  let η := c.envForRC11 p v display
  (vertices (ids p).length).filterMap fun a =>
    if η.active a && η.visible a then
      let e := c.event a
      match e.thread with
      | .initial => none
      | .ordinary t => some (a, ⟨actionId p a, t, e.form⟩)
    else none

def projectedActions (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) : List ActionView :=
  (projectedIndexedActions p v c display).map Prod.snd

/-- Assemble the same generic ID-level fields from a concrete result. -/
def extractWith (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) (result : Except Error (ConcreteRC11.Result (ids p).length)) : Except Error Outcome := do
  match ← result with
  | .partitionMismatch => return .partitionMismatch
  | .witnessRejected => return .witnessRejected
  | .checked report =>
    if !report.consistent then return .inconsistent
    let actions := projectedActions p v c display
    let pairs := reportRelation p v c display
    return .execution
      { blocking := footprint p v c display
        preexec := ⟨actions, (actions.map ActionView.thread).eraseDups, pairs .po, pairs .asw⟩
        witness := ⟨pairs .rf, pairs .co, []⟩
        derived := report.outputs.map fun (name, es) => (name, projectEdges p es)
        ub := report.ub.map fun (name, es) => (name, projectEdges p es)
        raceFree := report.raceFree }

/-- A CAT-inconsistent candidate produces no execution view. A consistent candidate
with a reported UB pair does produce a view, with `raceFree = false`. -/
def extract (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) : Except Error Outcome :=
  extractWith p v c display (ConcreteRC11.run p v c display)

end Silmaril.Cerberus.Bmc.GenericExtraction
