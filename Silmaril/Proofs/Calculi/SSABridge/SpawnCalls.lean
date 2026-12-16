module

public import Silmaril.Calculi.SSABridge.Spawn.Defs
public import Silmaril.Proofs.Calculi.SSABridge.TreeValues

public section

namespace Silmaril.Calculi.SSABridge.Spawn.Proofs

open SSA (Tree)
open SSA.Machine (Sched)
open Isotope (BoundCtx)
open Isotope.LetParIter
open Isotope.LetParIter.Institution (Expr)
open Isotope.Parallel (Derivation)
open Isotope.Semantics
open Parallel (Typed pack packTree carrier environment unpack tuple tupleTy)
open Parallel.Proofs (pack_pair pack_inl pack_inr pack_ret)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W) {Γ : SSA.Ctx S} {A : S.Ty}

attribute [local instance] SSA.Machine.instNominalPUnit

set_option backward.isDefEq.respectTransparency false

section Native

variable {Φ : Type} [HasTy Φ (Ty S.Base)] (J : InstructionModel (Ty.denote I.base) Φ (Threads I))
  {n : Nat} {β : BoundCtx (Ty S.Base) n} {X Y Z : Ty S.Base}
  {a b : Tm Empty Φ n} {c d : Tm Empty Φ (n + 1)} {e : Tm Empty Φ (n + 2)}
  (ρ : BoundEnv (Ty.denote I.base) β)

theorem eval_lift (da : Derivation Φ .nil β a X) (x : Ty.denote I.base Y) :
    eval I J (Typing.lift da) (ρ.snoc x) = eval I J da ρ := by
  let _ := threadMonad I
  exact Parallel.Proofs.denote_lift I J I.sch.joinP (control I) _ da ρ x

private theorem eval_bv (i : Fin n) : eval I J (.bv (i := i)) ρ = Sched.lift N (Tree.ret (ρ i)) := by
  rw [eval, Derivation.denote]
  rfl

private theorem eval_pair (da : Derivation Φ .nil β a X) (db : Derivation Φ .nil β b Y) :
    eval I J (.pair da db) ρ = I.sch.seqS (eval I J da ρ) (fun x =>
      I.sch.seqS (eval I J db ρ) (fun y => Sched.lift N (Tree.ret (x, y)))) := by
  rw [eval, Derivation.denote]
  rfl

private theorem eval_op (f : Φ) (da : Derivation Φ .nil β a (instrSrc f)) :
    eval I J (.op (f := f) da) ρ = I.sch.seqS (eval I J da ρ) (J.eval f) := by
  rw [eval, Derivation.denote]
  rfl

theorem eval_let (da : Derivation Φ .nil β a X) (dc : Derivation Φ .nil (.snoc β X) c Y) :
    eval I J (.let₁ da dc) ρ = I.sch.seqS (eval I J da ρ) (fun x => eval I J dc (ρ.snoc x)) := by
  rw [eval, Derivation.denote]
  rfl

private theorem eval_par (da : Derivation Φ .nil β a X) (db : Derivation Φ .nil β b Y) :
    eval I J (.par da db) ρ = I.sch.joinP (eval I J da ρ) (eval I J db ρ) := by
  rw [eval, Derivation.denote]
  exact I.sch.seqS_ret_lift _

theorem eval_join (da : Derivation Φ .nil β a X) (db : Derivation Φ .nil β b Y)
    (de : Derivation Φ .nil (.snoc (.snoc β X) Y) e Z) :
    eval I J (.let₂ (.par da db) de) ρ =
      I.sch.seqS (I.sch.joinP (eval I J da ρ) (eval I J db ρ)) (fun p => eval I J de ((ρ.snoc p.1).snoc p.2)) := by
  rw [eval, Derivation.denote]
  change I.sch.seqS (eval I J (.par da db) ρ) _ = _
  rw [eval_par]
  rfl

theorem eval_case (da : Derivation Φ .nil β a (.coprod X Y))
    (dc : Derivation Φ .nil (.snoc β X) c Z) (dd : Derivation Φ .nil (.snoc β Y) d Z) :
    eval I J (.case (h := hasCase) da dc dd) ρ =
      I.sch.seqS (eval I J da ρ) (Sum.elim (fun x => eval I J dc (ρ.snoc x))
        (fun y => eval I J dd (ρ.snoc y))) := by
  rw [eval, Derivation.denote]
  refine congrArg (I.sch.seqS (eval I J da ρ)) ?_
  funext x
  cases x <;> rfl

theorem eval_iter (da : Derivation Φ .nil β a X)
    (dc : Derivation Φ .nil (.snoc β X) c (.coprod Y X)) :
    eval I J (.iter (h := rfl) da dc) ρ =
      I.sch.seqS (eval I J da ρ) (fun x =>
        I.sch.iterS (fun y => eval I J dc (ρ.snoc y)) (x, Tree.fs N (Tree.ret PUnit.unit))) := by
  rw [eval, Derivation.denote]
  change I.sch.seqS (eval I J da ρ) (fun x => I.sch.iterS
    (fun y => I.sch.seqS (eval I J dc (ρ.snoc y)) (fun z => Sched.lift N (Tree.ret z)))
    (x, Tree.fs N (Tree.ret PUnit.unit))) = _
  simp only [Sched.seqS_ret_lift]

end Native

variable {k : Nat} (γ : I.env Γ)

private theorem frame_den :
    eval I (model I k) (frame (signature I k) Γ).typing (environment I γ) =
      Sched.lift N (Tree.ret (pack I (I.val (tuple Γ) γ))) := by
  induction Γ with
  | nil =>
    simp only [frame, eval, Derivation.denote]
    rfl
  | cons A Γ ih =>
    obtain ⟨γ, a⟩ := γ
    simp only [frame, tuple, SSA.Ref.Model.val, SSA.Ref.Model.var, SSA.Tm.wk,
      SSA.Ref.Model.val_ren, SSA.Ref.Model.renEnv_wk]
    rw [eval_pair, eval_bv]
    change I.sch.seqS (eval I (model I k) _ ((environment I γ).snoc (pack I a))) _ = _
    rw [eval_lift, ih, Sched.seqS_lift_ret, Sched.seqS_lift_ret, pack_pair]
    rfl

private theorem capture_tuple : capture I Γ (pack I (I.val (tuple Γ) γ)) = γ := by
  simp [capture, pack, Parallel.unpack_tuple]

theorem region_den (a : Typed (Parallel.extended I) Γ A) :
    eval I (model I k) (region I k a).typing (environment I γ) =
      Sched.lift N (packTree I (Parallel.run I a γ)) := by
  simp only [region, Expr.op]
  rw [eval_op, frame_den, Sched.seqS_lift_ret]
  cases k <;> simp only [model, calls, capture_tuple]

theorem value_den (v : SSA.Tm S .pure Γ A) :
    eval I (model I k) (region I k ((Parallel.enriched I).value v)).typing (environment I γ) =
      Sched.lift N (Tree.ret (pack I (I.val v γ))) := by
  rw [region_den]
  simp only [Parallel.run, packTree, cast_cast, cast_eq, Parallel.Encoder.value, Parallel.enriched,
    Parallel.inject_den, Parallel.evaluate_value]

theorem start_den (a : Typed (signature I k) Γ .unit) :
    eval I (model I (k + 1)) (start I k a).typing (environment I γ) =
      Sched.spawnR N (Sched.close (eval I (model I k) a.typing (environment I γ))) := by
  simp only [start, Expr.op]
  rw [eval_op, frame_den, Sched.seqS_lift_ret]
  simp only [model, calls, capture_tuple]

end Silmaril.Calculi.SSABridge.Spawn.Proofs
