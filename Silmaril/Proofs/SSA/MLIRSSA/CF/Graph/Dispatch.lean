module

public import Silmaril.Proofs.SSA.MLIRSSA.CF.Graph.Arguments
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms

@[expose] public section

namespace Silmaril.Proofs.MLIRSSA.CF

open Silmaril.MLIRSSA.CF
open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Eval)
open MLIR.CF (Frame)
open SSA.LTm (cat whBody whFix)
open CategoryTheory

variable {O : OpSignature} (ev : Eval O) {A I R : List Width} {D : List (List Width)}

theorem bind_single {α β γ : Type} {f : α → Set β} (g : α × β → Set γ)
    {x : α} {y : β} (h : f x = {y}) : SSA.TypeModel.Rel.bind f g x = g (x, y) := by
  ext z
  simp [SSA.TypeModel.Rel.bind, h]

theorem app_slot (l : Label D A) :
    (slot O l).appL (L := [layout R]) = dest O R l := by
  induction l with
  | head => rfl
  | tail _ ih => exact congrArg SSA.Var.s ih

variable {X : SSA.Ctx (vocab O)} {L : (vocab O).LTy}

theorem cat_reply
    (s : SSA.Lbl (vocab O) X L (SSA.lty [layout R]))
    (t : SSA.Lbl (vocab O) X L (SSA.lty (internal O D)))
    (d : (interp ev).ctx X) (r : Reply D R) :
    (interp ev).interpL (cat (internal O D) s t) (d, reply ev r) =
      Sum.elim (fun fr => (interp ev).interpL t (d, frameTag ev fr))
        (fun vs => (interp ev).interpL s (d, resultTag ev vs)) r := by
  cases r with
  | inl fr =>
    simp only [reply]
    erw [← app_slot (O := O) (R := R) fr.label, ← project,
      (interp ev).sound_lab (SSA.LEqv.proj_cat_appL _ s t), project]
    rfl
  | inr vs =>
    unfold reply finish
    erw [← project, (interp ev).sound_lab (SSA.LEqv.proj_cat_appR _ _ s t), project]
    rfl

abbrev body (g : Graph O D I R) :=
  (interp ev).interpL (whBody (internal O D) (fun _ k => (successors g k).tr))

abbrev fixpoint (g : Graph O D I R) :=
  (interp ev).interpL (whFix (internal O D) (fun _ k => (successors g k).tr))

def stepTag (r : Reply D R) :
    (interp ev).ty (SSA.lty [layout R]).erase ⊕ (interp ev).ty (SSA.lty (internal O D)).erase :=
  Sum.elim (fun fr => .inr (frameTag ev fr)) (fun y => .inl (resultTag ev y)) r

theorem body_eval (g : Graph O D I R) (x : Env I) (fr : Frame (Label D)) :
    body ev g (initial ev x, frameTag ev fr) =
      {stepTag ev (execute ev (g.block fr.label) (fr.args.append x))} := by
  unfold body whBody frameTag
  erw [← project, (interp ev).sound_lab (SSA.LEqv.proj_rcd _ _)]
  change SSA.TypeModel.Rel.bind _ _ _ = _
  erw [bind_single _ (successor_eval ev g x fr), cat_reply]
  cases execute ev (g.block fr.label) (fr.args.append x) <;> rfl

theorem lexical_eval (g : Graph O D I R) (x : Env I) :
    (interp ev).interpL (lexical g).tr (initial ev x) =
      Sum.elim (fun fr => fixpoint ev g (initial ev x, frameTag ev fr))
        (fun y => {resultTag ev y}) (execute ev g.entry x) := by
  change SSA.TypeModel.Rel.bind _ _ _ = _
  erw [bind_single _ (entry_eval ev g x), cat_reply]
  rfl

theorem fix_eval (g : Graph O D I R) (x : Env I) (fr : Frame (Label D)) :
    fixpoint ev g (initial ev x, frameTag ev fr) =
      SSA.TypeModel.Rel.iter (body ev g) (initial ev x, frameTag ev fr) :=
  congrFun (SSA.TypeModel.Rel.bind_pure _) _

end Silmaril.Proofs.MLIRSSA.CF
