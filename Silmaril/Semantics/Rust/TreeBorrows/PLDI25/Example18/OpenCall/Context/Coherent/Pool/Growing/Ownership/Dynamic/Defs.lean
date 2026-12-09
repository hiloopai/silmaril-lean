module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic

open OpenCall (Program ScalarRel seq callExpr)

/-- A memory-free peer can keep taking the installed self-call. -/
@[expose] def spinCode : Source.Expr := callExpr "ownedSpin" (.val [])

@[expose] def SpinTable (program : Program) : Prop :=
  program "ownedSpin" = some ⟨"unused", spinCode⟩

/-- The certified fragment uses paired discards and forks. A source-only
store matches the target's poison discard. A fork transfers the blocks
needed by the child program. -/
inductive Plan where
  | result (value : Source.Result)
  | spin
  | discard (value : Source.Result) (tail : Plan)
  | store (block : Block) (tag : Sparse.NumericTag) (value : Sparse.Scalar) (tail : Plan)
  | fork (parent child : Plan)

@[expose] def Plan.code (target : Bool) : Plan → Source.Expr
  | .result v => v.toExpr
  | .spin => spinCode
  | .discard v tail => seq v.toExpr (tail.code target)
  | .store b tag value tail =>
    seq (if target then .val [.poison] else Callee.store ⟨(b, 0), tag, 1⟩ value) (tail.code target)
  | .fork parent child => seq (.fork (child.code target)) (parent.code target)

@[expose] def Plan.thread (target : Bool) (plan : Plan) : Thread := asThread (plan.code target)

/-- Includes private roots needed by the entire residual plan, including
future descendants that have not yet received a physical slot. -/
@[expose] def Plan.roots : Plan → List (Block × Sparse.NumericTag)
  | .result _ | .spin => []
  | .discard _ tail => tail.roots
  | .store block tag _ tail => (block, tag) :: tail.roots
  | .fork parent child => parent.roots ++ child.roots

@[expose] def Plan.transfer (plan : Plan) (block : Block) : Bool :=
  plan.roots.any (fun root => root.1 == block)

@[expose] def Plan.Separated : Plan → Prop
  | .result _ | .spin => True
  | .discard _ tail | .store _ _ _ tail => tail.Separated
  | .fork parent child =>
    parent.Separated ∧ child.Separated ∧
      ∀ root ∈ parent.roots, child.transfer root.1 = false

/-- Only a physical birth can change the assignment. The transfer is
determined by the actual spawned plan and pre-birth pool length. -/
inductive AssignmentStep (before : Assignment) (parent fresh : Nat) :
    List Source.Expr → Assignment → Prop where
  | same : AssignmentStep before parent fresh [] before
  | birth (child : Plan) :
      AssignmentStep before parent fresh [child.code true] (split before parent fresh child.transfer)

/-- Required root values can evolve within their assigned slot. The
physical lookup and local classifier must continue to hold. -/
structure Fits (view : HeapletView) (assigned : Assignment) (index : Nat)
    (source : Sparse.State) (plan : Plan) : Prop where
  separated : plan.Separated
  roots : ∀ root ∈ plan.roots, ∃ old, LocalByte view assigned index root.1 root.2 old source

/-- Current physical interpretation of a forest of residual plans. The
assignment is part of the witness and can change on a physical append. -/
structure WithPlans (rel : ScalarRel) (view : HeapletView) (owners : CallMap)
    (assigned : Assignment) (plans : List Plan) (t s : Pool) : Prop where
  related : StateRel rel view owners t.state s.state
  wf : Source.StateWF s.state
  targetCode : t.threads = plans.map (Plan.thread true)
  sourceCode : s.threads = plans.map (Plan.thread false)
  inside : AssignedWithin assigned s
  fits : ∀ {i plan}, plans[i]? = some plan → Fits view assigned i s.state plan

@[expose] def Related (rel : ScalarRel) (view : HeapletView) (owners : CallMap)
    (assigned : Assignment) (t s : Pool) : Prop :=
  ∃ plans, WithPlans rel view owners assigned plans t s

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic
