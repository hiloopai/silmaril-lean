module

public import Silmaril.SSA.MLIRSSA.CF.Enumeration.Defs

public section

namespace Silmaril.Proofs.MLIRSSA.CF

open Silmaril.MLIRSSA.CF
open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Code Eval)
open MLIR.CF (Frame Edge Terminator Cfg Block)

theorem layout_eq_packet : (A : List Width) → layout A = Silmaril.MLIRSSA.packet A.get
  | [] => rfl
  | [_] => rfl
  | w :: v :: vs => congrArg (SSA.Ty.prod (.base w)) (layout_eq_packet (v :: vs))

variable {L K : List Width → Type} {Γ R I : List Width} {O : OpSignature}
  (f : Relabel L K) (ev : Eval O)

theorem term_eval (t : Terminator L R Γ) (e : Env Γ) :
    (f.term t).eval e = Sum.map f.frame id (t.eval e) := by
  cases t with
  | br => rfl
  | ret => rfl
  | condBr x _ _ =>
    unfold Relabel.term Terminator.eval
    cases h : (e.get x).getLsbD 0 <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem map_eval (b : Block O L Γ R) (e : Env Γ) :
    (b.mapTerm f.term).eval ev (fun t x => t.eval x) e =
      Sum.map f.frame id (b.eval ev (fun t x => t.eval x) e) := by
  induction b with
  | terminator t => exact term_eval f t e
  | letOp p vs b ih => exact ih (.cons (ev p (vs.eval e)) e)

theorem runBlock_cfg (g : Cfg O L I R) (x : Env I) (n : Nat) (b : Block O L Γ R) (e : Env Γ) :
    (f.cfg g).runBlock ev x n (b.mapTerm f.term) e = g.runBlock ev x n b e := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih =>
    rw [Cfg.runBlock, Cfg.runBlock, map_eval]
    cases b.eval ev (fun t x => t.eval x) e with
    | inr => rfl
    | inl fr =>
      change (f.cfg g).runBlock ev x n
        ((g.block ((f _).symm (f _ fr.label))).mapTerm f.term) (fr.args.append x) = _
      rw [Equiv.symm_apply_apply]
      exact ih _ _

theorem block_inverse (b : Block O L Γ R) :
    (b.mapTerm f.term).mapTerm f.inverse.term = b := by
  induction b with
  | terminator t =>
    cases t <;> simp only [Code.mapTerm, Relabel.term, Relabel.edge, Relabel.inverse,
      Equiv.symm_apply_apply]
  | letOp p vs b ih => exact congrArg (Code.letOp p vs) ih

theorem cfg_inverse (g : Cfg O L I R) : f.inverse.cfg (f.cfg g) = g := by
  unfold Relabel.cfg
  congr 1
  · exact block_inverse f _
  · funext A l
    change ((g.block ((f A).symm (f A l))).mapTerm f.term).mapTerm f.inverse.term = _
    rw [Equiv.symm_apply_apply, block_inverse]

end Silmaril.Proofs.MLIRSSA.CF
