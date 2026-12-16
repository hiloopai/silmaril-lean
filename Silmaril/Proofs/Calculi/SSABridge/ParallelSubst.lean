module

public import Silmaril.Calculi.SSABridge.Parallel.Defs
public import Silmaril.Calculi.SSABridge.Fragments.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Subst.Thms
public import Silmaril.SSA.Krishnaswami.Trans.DSubst.Thms

/-! The binder calculations follow native LetIter's structural substitution
lemmas, with an additional parallel product in the grammar. -/

public section

namespace Silmaril.Calculi.SSABridge.Parallel.Proofs

open Isotope.Parallel (Tm)
open Isotope.Parallel.Tm

section Binders

variable {S : SSA.Sig} {n m k : Nat}

private theorem up_comp (r : Fin n → Fin m) (s : Fin m → Fin k) :
    up (fun i => s (r i)) = fun i => up s (up r i) :=
  Isotope.LetIter.LocallyNameless.Tm.up_comp r s

private theorem rename_comp (r : Fin n → Fin m) (s : Fin m → Fin k) (t : Code S n) :
    (t.rename r).rename s = t.rename (fun i => s (r i)) := by
  induction t generalizing m k <;> simp_all only [Tm.rename, ← up_comp]

private theorem lift_rename (r : Fin n → Fin m) (t : Code S n) :
    t.lift.rename (up r) = (t.rename r).lift := by
  rw [lift, rename_comp, lift, rename_comp]
  rfl

private theorem rename_upSub (r : Fin m → Fin k) (s : Fin n → Code S m) :
    (fun i => (upSub s i).rename (up r)) = upSub (fun i => (s i).rename r) := by
  funext i
  exact Fin.cases rfl (fun j => lift_rename r (s j)) i

private theorem rename_subst (r : Fin m → Fin k) (s : Fin n → Code S m) (t : Code S n) :
    (t.bsubst s).rename r = t.bsubst (fun i => (s i).rename r) := by
  induction t generalizing m k <;> simp_all only [bsubst, Tm.rename, rename_upSub]

private theorem upSub_rename (s : Fin m → Code S k) (r : Fin n → Fin m) :
    (fun i => upSub s (up r i)) = upSub (fun i => s (r i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem subst_rename (s : Fin m → Code S k) (r : Fin n → Fin m) (t : Code S n) :
    (t.rename r).bsubst s = t.bsubst (fun i => s (r i)) := by
  induction t generalizing m k <;> simp_all only [bsubst, Tm.rename, upSub_rename]

private theorem subst_lift (s : Fin n → Code S m) (t : Code S n) :
    t.lift.bsubst (upSub s) = (t.bsubst s).lift := by
  rw [lift, subst_rename, lift, rename_subst]
  rfl

private theorem upSub_comp (s : Fin n → Code S m) (q : Fin m → Code S k) :
    (fun i => (upSub s i).bsubst (upSub q)) = upSub (fun i => (s i).bsubst q) := by
  funext i
  exact Fin.cases rfl (fun j => subst_lift q (s j)) i

private theorem subst_comp (s : Fin n → Code S m) (q : Fin m → Code S k) (t : Code S n) :
    (t.bsubst s).bsubst q = t.bsubst (fun i => (s i).bsubst q) := by
  induction t generalizing m k <;> simp_all only [bsubst, upSub_comp]

private theorem upSub_id : upSub (Tm.bv : Fin n → Code S n) = .bv := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem subst_id (t : Code S n) : t.bsubst .bv = t := by
  induction t <;> simp_all only [bsubst, upSub_id]

private theorem subst_under (s : Fin n → Code S m) (t : Code S (n + 1)) :
    t.underBinder.bsubst (upSub (upSub s)) = (t.bsubst (upSub s)).underBinder := by
  rw [underBinder, subst_rename, underBinder, rename_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => (lift_rename Fin.succ (s j)).symm) i

private theorem subst_inst (s : Fin n → Code S m) (b : Code S (n + 1)) (a : Code S n) :
    (b.instantiate a).bsubst s = (b.bsubst (upSub s)).instantiate (a.bsubst s) := by
  rw [instantiate, subst_comp, instantiate, subst_comp]
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change s j = (s j).lift.bsubst _
  rw [lift, subst_rename]
  exact (subst_id (s j)).symm

end Binders

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} {Γ Δ : SSA.Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy}
  {I : SSA.Ref.Model N S W}

private theorem values_lift (σ : SSA.Subst Γ Δ) :
    values (σ.lift (A := A)) = upSub (values σ) := by
  funext i
  unfold values
  rw [substitution_lift]
  refine Fin.cases rfl (fun j => ?_) i
  exact Isotope.LetParIter.embed_rename Fin.succ (substitution σ j)

private theorem subst_value (v : SSA.Tm S .pure Γ A) (σ : SSA.Subst Γ Δ) :
    toParIter (v.subst σ) = (toParIter v).bsubst (values σ) :=
  toParIter_subst v σ

private theorem subst_sequence (σ : SSA.Subst Γ Δ) (a : Code S (P.ext Γ).length)
    (b : Code S (Γ.length + 1)) :
    (sequence Γ P a b).bsubst (values (P.extSubst σ)) =
      sequence Δ P (a.bsubst (values (P.extSubst σ))) (b.bsubst (upSub (values σ))) := by
  cases P <;> simp only [SSA.CTy.extSubst, values_lift, sequence, bsubst, subst_under]

theorem lower_subst (t : SSA.Ref.RTm I Γ L P) (σ : SSA.Subst Γ Δ) :
    lower (t.subst σ) = (lower t).map (fun a => a.bsubst (values (P.extSubst σ))) := by
  induction t generalizing Δ <;>
    simp only [SSA.Ref.RTm.subst, lower, *, bind, pure, Option.map_bind, Option.bind_map,
      Function.comp_def, Option.map_some, Option.map_none, subst_sequence, SSA.CTy.extSubst,
      values_lift, subst_value, bsubst, subst_inst, subst_under] <;> rfl

end Silmaril.Calculi.SSABridge.Parallel.Proofs
