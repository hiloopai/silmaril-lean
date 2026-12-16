module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Models

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs

open Silmaril.MLIR
open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.SCF.IfWhile (LoopArm)
open _root_.SSA (Tree)
open Traces (outputs)

variable {O : Pure.OpSignature} (ev : Pure.Eval O) {Γ I J R : List Width} {w : Width}
  {T : List Width → Type} {X Y : Type}

local notation "M" => total ev

private theorem node_eq {q : Traces.Request M} (k : Traces.Reply M q → Computation M X) :
    outputs M (Tree.node q k) = outputs M (k (Traces.respond (pureOps ev) q)) := by
  have h : Tree.node q k = Tree.bind (Tree.op q) k := by
    rw [Tree.op, Tree.bind_node]
    simp only [Tree.ret_bind]
  rw [h, Traces.outputs_bind, Traces.outputs_op, Traces.allowed_deterministic]
  simp only [Set.mem_singleton_iff, exists_eq_left, Set.ofPred_mem_eq]

private theorem reply_eq (op : O Γ w) (x : Arith.Env Γ) :
    Traces.respond (pureOps ev) (request M op x ()) = answer ev (.cons (w := w) (ev op x) .nil) := by
  change answer ev (.cons (w := w) (ev op (unpack M Γ (pack M x))) .nil) = _
  rw [unpack_pack]

theorem eval_outputs (finish : ∀ {Γ}, T Γ → Arith.Env Γ → Y) (k : End M T X)
    (fail : Error M → Computation M X) (f : Y → Set X)
    (eq : ∀ {Γ} (t : T Γ) x, outputs M (k t x ()) = f (finish t x))
    (code : Pure.Code O T Γ) (x : Arith.Env Γ) :
    outputs M (eval M k fail code x ()) = f (code.eval ev finish x) := by
  induction code with
  | terminator t => exact eq _ _
  | letOp op args rest ih =>
    erw [eval, node_eq, reply_eq]
    exact ih _

theorem yield_outputs (code : Pure.Code O (SCF.Yield R) Γ) (x : Arith.Env Γ) :
    outputs M (evaluateYield M code x ()) = {answer ev (code.eval ev SCF.Yield.eval x)} :=
  eval_outputs ev SCF.Yield.eval _ _ (fun y => {answer ev y}) (fun _ _ => Traces.outputs_ret _ _) code x

variable (l : LoopArm O I J) (x : Arith.Env I) (z : Arith.Env l.Captures)

@[expose] def test (v : Arith.Env l.State) : Bool × Arith.Env l.Payload :=
  l.before.eval ev SCF.Condition.eval ((v.append z).append x)

@[expose] def next (p : Arith.Env l.Payload) : Arith.Env l.State :=
  l.after.eval ev SCF.Yield.eval ((p.append z).append x)

@[expose] def finish (p : Arith.Env l.Payload) : Arith.Env J :=
  l.tail.eval ev SCF.Yield.eval ((p.append z).append x)

theorem check_outputs (k : Bool → Point M l.Payload → Computation M X)
    (fail : Error M → Computation M X) (v : Arith.Env l.State) :
    outputs M (check M l x z k fail (v, ())) =
      outputs M (k (test ev l x z v).1 ((test ev l x z v).2, ())) := by
  refine eval_outputs ev SCF.Condition.eval _ _ (fun t => outputs M (k t.1 (t.2, ()))) ?_ l.before _
  intro _ t y
  cases t.eval y; rfl

@[expose] def decideStep (b : Bool) (p : Arith.Env l.Payload) : Exit M l.Payload ⊕ Point M l.Payload :=
  if b then .inr (p, ()) else .inl (.inr (p, ()))

theorem repeat_outputs (p : Arith.Env l.Payload) :
    outputs M (repeatStep M l x z (p, ())) =
      {decideStep ev l (test ev l x z (next ev l x z p)).1 (test ev l x z (next ev l x z p)).2} := by
  refine eval_outputs ev SCF.Yield.eval _ _
    (fun v => {decideStep ev l (test ev l x z v).1 (test ev l x z v).2}) ?_ l.after _
  intro _ t y
  erw [check_outputs, Traces.outputs_ret]; rfl

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs
