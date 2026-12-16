module

public import Silmaril.Calculi.SSABridge.Ghosts.Defs
public import Silmaril.Proofs.Calculi.SSABridge.Trees
public import Silmaril.SSA.Krishnaswami.Ref.Ren.Thms

public section

namespace Silmaril.Calculi.SSABridge.Parallel.Proofs

open Isotope.Parallel.Institution
open SSA (Tree)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)
  {Γ : SSA.Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy}

set_option backward.isDefEq.respectTransparency false in
theorem unpack_tuple (γ : I.env Γ) : unpack I Γ (I.val (tuple Γ) γ) = γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    obtain ⟨γ, a⟩ := γ
    simp only [tuple, unpack, SSA.Ref.Model.val, SSA.Ref.Model.var, SSA.Tm.wk,
      SSA.Ref.Model.val_ren, SSA.Ref.Model.renEnv_wk, ih]

theorem inject_den (a : Typed (original S) Γ A) (γ : I.env Γ) :
    evalWith I (fullInstructions I) (inject I a).typing (environment I γ) =
      evaluate I a.typing (environment I γ) := by
  let _ := treeMonad I
  exact denote_mapInstr (fullInstructions I) I.sch.inter (control I) (inclusion I)
    a.typing (fun x => x.elim) (environment I γ)

set_option backward.isDefEq.respectTransparency false in
private theorem ghost_den (g : Ghost I Γ A) (a : Typed (extended I) Γ A)
    (h : (enriched I).ghost g = some a) (γ : I.env Γ) :
    evalWith I (fullInstructions I) a.typing (environment I γ) = packTree I (g.tree I γ) := by
  simp only [enriched, Option.some.injEq] at h
  subst a
  rw [eval_op, inject_den, evaluate_value, Tree.ret_bind]
  simp [fullInstructions, pack, unpack_tuple]

private theorem emits_bind {X Y : Type} {a : Option X} {f : X → Option Y}
    (ha : a.isSome) (hf : ∀ x, (f x).isSome) : (a.bind f).isSome := by
  cases a with
  | none => cases ha
  | some x => exact hf x

theorem emit_total (t : SSA.Ref.RTm I Γ L P) : ((enriched I).emit t).isSome := by
  induction t <;> simp only [Encoder.emit, bind, pure]
  all_goals repeat' first | assumption | apply emits_bind | intro x | rfl

theorem enriched_den (t : SSA.Ref.RTm I Γ L P) {a : Typed (extended I) (P.ext Γ) L.erase}
    (h : (enriched I).emit t = some a) (γ : I.env (P.ext Γ)) :
    run I a γ = source I t γ := by
  have he := emit_den I (enriched I) (fullInstructions I) (inject_den I) (ghost_den I) t h γ
  simp [run, he, packTree]

end Silmaril.Calculi.SSABridge.Parallel.Proofs
