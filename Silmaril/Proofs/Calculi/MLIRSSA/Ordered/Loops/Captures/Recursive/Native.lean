module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Semantics
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Composition

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Proofs

open Silmaril.MLIR
open _root_.SSA (Tree)
open Captures.Proofs (eval_congr)
open SCF.IfWhile (Arm LoopArm)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ J R : Ctx} {X : Type}

private theorem bind_plain (k : Kind) (b : Pure.Code O k.Term Γ)
    (fail : Error M → Computation M X) (h : k.Value × M.State → Computation M X)
    (x : Arith.Env Γ) (s : M.State) :
    Tree.bind (eval M (plain k b) (x, s)) (Sum.elim fail h) =
      Captures.eval M (fun t y u => h (k.read t y, u)) fail b x s := by
  induction b generalizing s with
  | terminator t => exact Tree.ret_bind _ _
  | letOp op xs rest ih =>
    erw [plain, eval, call, Tree.bind_node, Captures.eval]
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | inl e => erw [Sum.elim_inl, Tree.ret_bind]; rfl
    | inr p => exact ih _ _

private theorem plain_yield (b : Pure.Code O (SCF.Yield R) Γ) (x : Arith.Env Γ) (s : M.State) :
    behavior M (plain (.yield R) b) x s = evaluateYield M b x s :=
  bind_plain M (.yield R) b _ _ x s

variable (l : LoopArm O Γ J) (x : Arith.Env Γ) (z : Arith.Env l.Captures)

local notation "test" => eval M (plain (Kind.condition l.Payload) l.before) ∘ extend M x z
local notation "body" => eval M (plain (Kind.yield l.State) l.after) ∘ extend M x z

private theorem step_eq : step M (test) (body) = repeatStep M l x z := by
  funext v
  erw [step, bind_chain, Function.comp_apply, bind_plain, repeatStep]
  refine eval_congr M ?_ (fun _ => rfl) _ _ _
  intro _ t y u
  erw [Function.comp_apply, bind_plain]
  rfl

private theorem iterate_eq (v : Point M l.State) :
    chain M (iterate M (test) (body) v) (fun p =>
      evaluateYield M l.tail (extend M x z p).1 p.2) = loopTree M l x z v := by
  erw [iterate, chain_assoc, step_eq]
  unfold chain
  erw [Function.comp_apply, bind_plain, loopTree, check]
  refine eval_congr M ?_ (fun _ => rfl) _ _ _
  intro _ t y u
  change Tree.bind (if (t.eval y).1 then _ else _) _ = if (t.eval y).1 then _ else _
  cases (t.eval y).1
  · exact Tree.ret_bind _ _
  · rfl

theorem arm_eq (a : Arm O Γ J) (s : M.State) :
    behavior M (fromArm a) x s = armTree M a x s := by
  cases a with
  | straight b => exact plain_yield M b x s
  | loop l =>
    erw [behavior, fromArm, eval, loop, chain_assoc, chain, bind_plain, armTree]
    refine eval_congr M ?_ (fun _ => rfl) _ _ _
    intro _ t y u
    change _ = loopTree M l x (t.captures.eval y) (t.init.eval y, u)
    erw [chain_assoc, ← iterate_eq]
    exact chain_congr M _ (fun p => plain_yield M _ _ _)

private theorem cont_eq (b : Pure.Code O (SCF.Return R) Γ) (s : M.State) :
    behavior M (plain (.yield R) (b.mapTerm (fun (.ret xs) => .yield xs))) x s =
      Captures.eval M (fun t y u => Tree.ret (.inr (pack M (t.eval y), u)))
        (fun e => Tree.ret (.inl e)) b x s := by
  rw [plain_yield]
  induction b generalizing s with
  | terminator t => cases t; rfl
  | letOp op xs rest ih =>
    erw [evaluateYield, Pure.Code.mapTerm, Captures.eval, Captures.eval]
    exact congrArg _ (congrArg _ (funext fun p => ih _ _))

theorem embed_eq (q : SCF.IfWhile.Program O Γ R) (s : M.State) :
    behavior M (embed q) x s = native M q x s := by
  erw [behavior, embed, eval, choose, chain_assoc, native]
  dsimp only
  erw [← arm_eq, behavior, bind_chain]
  cases (x.get q.test).getLsbD 0 <;>
    refine chain_congr M _ (fun p => ?_) <;>
    erw [publish, Tree.ret_bind, Traces.resume, Sum.elim_inr, unpack_pack] <;>
    exact cont_eq M (p.1.append x) q.cont p.2

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Proofs
