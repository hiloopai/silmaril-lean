module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Closure
public import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Block
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Iteration

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs

open Silmaril.MLIR
open Silmaril.MLIR.SCF.IfWhile (LoopArm)
open _root_.SSA (Tree)
open Traces (source round)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {I J : List Arith.Width}
  (l : LoopArm O I J) (x : Arith.Env I) (z : Arith.Env l.Captures)

private def tagged (b : Bool) (p : Point M l.Payload) : Result M (.control 2 :: row (payload l)) :=
  .inr (.cons ⟨if b then 1 else 0⟩ (pack M ((p.1.append z).append x)), p.2)

private theorem cycle_eq (v : Point M l.Payload) :
    source M (cycle l) (input M ((v.1.append z).append x)) v.2 =
      eval M (fun t y s => check M l x z (fun b p => Tree.ret (tagged M l x z b p))
        (fun e => Tree.ret (.inl e)) (t.eval y, s)) (fun e => Tree.ret (.inl e))
        l.after ((v.1.append z).append x) v.2 := by
  refine block_eq M _ _ _ ?_ l.after v.2 (Fits.first M _) (Fits.first M _)
  rintro _ _ ⟨xs⟩ _ _ _ _ u hy hs
  refine before_eq M l x z _ _ ?_ (_, u) (fits_replace M hs (hy.select xs))
  intro _ ws e b p hw
  erw [source, hw]; rfl

theorem round_eq (v : Point M l.Payload) :
    round M (source M (cycle l)) (framePoint M l x z v) =
      Tree.bind (repeatStep M l x z v)
        (fun r => Tree.ret (r.map (frameExit M l x z) (framePoint M l x z))) := by
  erw [round, cycle_eq, repeatStep, bind_eval, bind_eval]
  refine eval_congr M ?_ ?_ _ _ _
  · intro Γ t y s
    unfold check
    erw [bind_eval, bind_eval]
    refine eval_congr M ?_ ?_ _ _ _
    · intro _ cond env u
      cases cond.eval env with
      | mk b p => cases b <;> erw [Tree.ret_bind, Tree.ret_bind] <;> rfl
    · intro e
      erw [Tree.ret_bind, Tree.ret_bind]; rfl
  · intro e
    erw [Tree.ret_bind, Tree.ret_bind]; rfl

theorem feedback_eq (v : Point M l.Payload) :
    Tree.dagger (round M (source M (cycle l))) (framePoint M l x z v) =
      Tree.bind (Tree.dagger (repeatStep M l x z) v) (fun r => Tree.ret (frameExit M l x z r)) :=
  transport _ _ _ _ (round_eq M l x z) v

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs
