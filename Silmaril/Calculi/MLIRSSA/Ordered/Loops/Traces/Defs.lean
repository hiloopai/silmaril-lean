module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Execution
public import Silmaril.SSA.ExpressionReflection.Model.Thms
public import Silmaril.SSA.Krishnaswami.Tree.DaggerLaws.Thms

/-!
# Ordered MLIR in Neel Krishnaswami's action-tree model of λ_iter

The interpretation exposes a primitive **before** consulting its relation.
An empty reply set therefore leaves a visible request. The tree's bottom
represents silent divergence. See `NOTICES/KrishnaswamiSSA` for the source.
-/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)
open _root_.SSA (Tree)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D)
  {g : Scope V} {a b : Row V}

/-- Keep the original signature and its total structural wiring. -/
def free : SSA.ExpressionReflection.Model (sig D) :=
  ⟨carrier (layout M), action M⟩

abbrev Request := (free M).Action
abbrev Reply := (free M).Reply
abbrev Event := Σ q : Request M, Reply M q
abbrev Trace := SSA.Path (Reply M)
abbrev Behavior (b : Row V) := Tree (Reply M) (Result M b)

/-- A request includes the ordered input tuple and incoming store.
A reply is a success or a tagged fault, each with an outgoing store. -/
def allowed (q : Request M) : Set (Reply M q) :=
  M.step q.1.op q.2.1 q.2.2

/-- Evaluate any actual λ_iter program of this signature in the existing
free interpretation. This definition does not inspect the compiler. -/
noncomputable def target (t : Program D g b) (env : Env M g) (s : M.State) : Behavior M b :=
  (free M).interp.interp t (.unit, (env, s))

/-- A fault bypasses the rest of the enclosing block. -/
def resume (k : Carry M a → Behavior M b) : Result M a → Behavior M b :=
  Sum.elim (fun e => Tree.ret (.inl e)) k

def round (body : Env M [a] → M.State → Behavior M (.control 2 :: a)) (p : Carry M a) :
    Tree (Reply M) (Result M a ⊕ Carry M a) :=
  Tree.bind (body (p.1, .unit) p.2) fun r => Tree.ret (turn M r)

/-- Compositional semantics of grouped MLIR. Least iteration collapses
silent backedges but retains every primitive in its original order. -/
noncomputable def source :
    {g : Scope V} → {b : Row V} → Code D g b → Env M g → M.State → Behavior M b
  | _, _, .yield w, env, s => Tree.ret (.inr (w.read .nil env, s))
  | _, _, .prim f w k, env, s =>
      Tree.node ⟨⟨_, _, f⟩, (w.read .nil env, s)⟩
        (resume M fun p => source k (env.snoc p.1) p.2)
  | _, _, .choose w arms k, env, s =>
      let .cons i x := w.read .nil env
      Tree.bind (source (arms i.down) (x, .unit) s)
        (resume M fun p => source k (env.snoc p.1) p.2)
  | _, _, .feedback w body k, env, s =>
      Tree.bind (Tree.dagger (round M (source body)) (w.read .nil env, s))
        (resume M fun p => source k (env.snoc p.1) p.2)

end Silmaril.MLIRSSA.Ordered.Loops.Traces
