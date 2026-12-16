module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Defs
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Control.Thms

/-! # A resumable interpreter for grouped MLIR, independent of λ_iter -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)
open _root_.SSA (Tree)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D)
  {g : Scope V} {a b : Row V}

/-- The last index is the profile of the answer being awaited.
A block saves its lexical environment. A loop saves just its body. -/
inductive Stack (b : Row V) : Row V → Type where
  | done : Stack b b
  | rest {g : Scope V} {a c : Row V} (env : Env M g) (k : Code D (g ++ [a]) c) (tail : Stack b c) : Stack b a
  | loop {a : Row V} (body : Code D [a] (.control 2 :: a)) (tail : Stack b a) : Stack b (.control 2 :: a)

inductive Config (b : Row V) where
  | eval {g : Scope V} {a : Row V} (code : Code D g a) (env : Env M g) (s : M.State) (k : Stack M b a)
  | answer {a : Row V} (r : Result M a) (k : Stack M b a)

def start (code : Code D g b) (env : Env M g) (s : M.State) : Config M b :=
  .eval code env s .done

/-- The next externally observable boundary. Each possible reply
has a typed continuation. The primitive relation decides admission. -/
inductive Head (b : Row V) where
  | done (r : Result M b)
  | ask (q : Request M) (k : Reply M q → Config M b)

variable {M}

def enter (body : Code D [a] (.control 2 :: a)) (k : Stack M b a) (p : Carry M a) : Config M b :=
  .eval body (p.1, .unit) p.2 (.loop body k)

/-- One control step. A request pauses before executing an effect.
A right result is an internal transition, including a backedge. -/
def advance : Config M b → Head M b ⊕ Config M b
  | .eval (.yield w) env s k => .inr (.answer (.inr (w.read .nil env, s)) k)
  | .eval (.prim f w next) env s k =>
      .inl (.ask ⟨⟨_, _, f⟩, (w.read .nil env, s)⟩ fun r => .answer r (.rest env next k))
  | .eval (.choose w arms next) env s k =>
      let .cons i xs := w.read .nil env
      .inr (.eval (arms i.down) (xs, .unit) s (.rest env next k))
  | .eval (.feedback w body next) env s k =>
      .inr (enter body (.rest env next k) (w.read .nil env, s))
  | .answer r .done => .inl (.done r)
  | .answer r (.rest env next k) =>
      .inr (r.elim (fun e => .answer (.inl e) k) (fun p => .eval next (env.snoc p.1) p.2 k))
  | .answer r (.loop body k) =>
      .inr ((turn M r).elim (fun y => .answer y k) (enter body k))

/-- Bounded search for the next boundary. Budget exhaustion suspends
the search exactly where it stopped. -/
def poll (n : Nat) (q : Config M b) := drive advance n q

def First (q : Config M b) (h : Head M b) : Prop :=
  SSA.TypeModel.Reach (fun x => {advance x}) q h

def Silent (q : Config M b) : Prop :=
  InfiniteTrace (fun x y => advance x = .inr y) q

/-- Execute one request using the earlier deterministic state transformer.
The general relational machine leaves the choice of a reply to its caller. -/
def respond (m : Ordered.Model D) (a : Request (deterministic m)) : Reply (deterministic m) a :=
  encode (m.step a.1.op a.2.1 a.2.2)

/-- Plug a returned value into a saved stack in the action-tree model. -/
noncomputable def Stack.apply : {a : Row V} → Stack M b a → Result M a → Behavior M b
  | _, .done, r => Tree.ret r
  | _, .rest env next k, r =>
      Tree.bind (resume M (fun p => source M next (env.snoc p.1) p.2) r) k.apply
  | _, .loop body k, r =>
      Tree.bind ((turn M r).elim Tree.ret (Tree.dagger (round M (source M body)))) k.apply

noncomputable def denote : Config M b → Behavior M b
  | .eval code env s k => Tree.bind (source M code env s) k.apply
  | .answer r k => k.apply r

noncomputable def Head.denote : Head M b → Behavior M b
  | .done r => Tree.ret r
  | .ask q k => Tree.node q (fun r => Traces.denote (k r))

end Silmaril.MLIRSSA.Ordered.Loops.Traces
