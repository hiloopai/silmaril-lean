module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Closure
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Cycle

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs

open Silmaril.MLIR
open Silmaril.MLIR.SCF.IfWhile (Arm LoopArm)
open _root_.SSA (Tree)
open Traces (source resume round)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {I J R : List Arith.Width} {g : Scope Empty}
  (l : LoopArm O I J) (x : Arith.Env I) (z : Arith.Env l.Captures)

private theorem last_fits (e : Env M g) (v : Data M (row R)) :
    Fits M (Layout.last g R) (e.snoc v) (unpack M R v) := by
  have h : Fits M _ _ _ := Fits.last M e (unpack M R v)
  rw [pack_unpack] at h
  exact @h

private theorem pass_eq (e : Env M g) (v : Carry M (row R)) :
    source M (.yield (Layout.all (Layout.last g R))) (e.snoc v.1) v.2 = Tree.ret (.inr v) := by
  erw [source, Fits.all (last_fits M e v.1), pack_unpack]

private theorem continue_eq (v : Point M l.Payload) :
    source M (branch l 1) (input M ((v.1.append z).append x)) v.2 =
      Tree.bind (Tree.dagger (repeatStep M l x z) v) (fun r => Tree.ret (frameExit M l x z r)) := by
  erw [branch, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), source, Fits.all (Fits.first M _)]
  rw [← feedback_eq]
  refine Eq.trans ?_ (Tree.bind_ret _)
  refine congrArg _ (funext fun r => ?_)
  cases r with
  | inl e => rfl
  | inr p => exact pass_eq M _ p

private theorem stop_eq (v : Point M l.Payload) :
    source M (branch l 0) (input M ((v.1.append z).append x)) v.2 =
      Tree.ret (.inr (framePoint M l x z v)) := by
  erw [branch, ite_eq_left rfl, source, Fits.all (Fits.first M _)]; rfl

private theorem loop_eq {ρ : Layout g (scope l.State l.Captures I)} {e : Env M g}
    (v : Point M l.State) (h : Fits M ρ e ((v.1.append z).append x)) :
    source M (checkedLoop l ρ) e v.2 = loopTree M l x z v := by
  unfold checkedLoop loopTree
  dsimp only
  refine before_eq M l x z _ _ ?_ v h
  intro g ws d b p hw
  erw [source, hw]
  let k := resume M fun (u : Carry M (row (payload l))) =>
    source M (yieldBlock l.tail (Layout.last g (payload l))) (d.snoc u.1) u.2
  cases b
  · change Tree.bind (source M (branch l 0) (input M ((p.1.append z).append x)) p.2) k = _
    erw [stop_eq M l x z p, Tree.ret_bind]
    exact yield_eq M _ _ (Fits.last M d ((p.1.append z).append x))
  · change Tree.bind (source M (branch l 1) (input M ((p.1.append z).append x)) p.2) k = _
    erw [continue_eq M l x z p, Tree.bind_assoc]
    refine congrArg _ (funext fun r => (Tree.ret_bind _ _).trans ?_)
    cases r with
    | inl => rfl
    | inr u => exact yield_eq M _ _ (Fits.last M d ((u.1.append z).append x))

theorem arm_eq (a : Arm O I J) (env : Arith.Env I) (s : M.State) :
    source M (arm a) (input M env) s = armTree M a env s := by
  cases a with
  | straight c => exact yield_eq M _ _ (Fits.first M env)
  | loop l =>
    refine block_eq M _ _ env ?_ l.setup s (Fits.first M env) (Fits.first M env)
    intro _ _ t _ _ _ _ u h parent
    exact loop_eq M l env _ (_, u) (Fits.append (Fits.append (h.select t.init) (h.select t.captures)) parent)

theorem close_eq (p : SCF.IfWhile.Program O I R) (env : Arith.Env I) (s : M.State) :
    source M (close p) (input M env) s = native M p env s := by
  have h : Fits M _ _ _ := Fits.first M env
  erw [close, source, test_eq M h p.test (Fits.all h), native]
  refine congrArg₂ Tree.bind ?_ (congrArg (resume M) (funext fun v => ?_))
  · cases (env.get p.test).getLsbD 0 <;> exact arm_eq M _ env s
  · have join : Fits M _ _ _ := Fits.append (last_fits M (input M env) v.1) (Fits.older h v.1)
    refine block_eq M _ _ _ ?_ p.cont v.2 join join
    rintro _ _ ⟨xs⟩ _ _ _ _ _ hy _
    erw [source, hy.pick]; rfl

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs
