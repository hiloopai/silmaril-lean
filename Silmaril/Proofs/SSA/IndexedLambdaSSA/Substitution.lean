module

public import Silmaril.SSA.IndexedLambdaSSA.Substitution.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms
public import Silmaril.SSA.Isotope.Institution.Relational.LetIter.Thms
import Silmaril.SSA.IndexedProducts.Thms

/-! # Commutation under case binders and CFG blocks -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA

open Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedProducts
open Silmaril.Isotope

universe u v w
variable {p : Profile} {Φ : Type u} {ν : Type v} {Ψ : Type w} {n m : Nat}

variable {k : Nat}

private theorem tag_map {X Y : Type*} (g : X → Y) {l r : X → X} {l' r' : Y → Y}
    (hl : ∀ a, g (l a) = l' (g a)) (hr : ∀ a, g (r a) = r' (g a))
    (i : Fin k) (a : X) : g (tag l r i a) = tag l' r' i (g a) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k => exact Fin.cases (hl a) (fun j => (hr _).trans (congrArg r' (ih j))) i

private theorem field_map {X Y : Type*} (g : X → Y) {l r : X → X} {l' r' : Y → Y}
    (hl : ∀ a, g (l a) = l' (g a)) (hr : ∀ a, g (r a) = r' (g a))
    (i : Fin k) (a : X) : g (field l r i a) = field l' r' i (g a) := by
  induction k generalizing a with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      refine Fin.cases (hl a) (fun j => ?_) i
      exact (ih j (r a)).trans (congrArg (field l' r' j) (hr a))

open DeBruijn (lift)
open LambdaSSA.Tm (liftSubst)

private theorem skip_rename (ρ : Nat → Nat) :
    lift (lift ρ) ∘ lift Nat.succ = lift Nat.succ ∘ lift ρ := by
  funext i
  cases i <;> rfl

private theorem skip_subst (σ : Nat → LambdaSSA.Tm Φ) :
    liftSubst (liftSubst σ) ∘ lift Nat.succ =
      fun i => (liftSubst σ i).rename (lift Nat.succ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((σ i).rename Nat.succ).rename Nat.succ =
      ((σ i).rename Nat.succ).rename (lift Nat.succ)
    rw [LambdaSSA.Tm.rename_comp, LambdaSSA.Tm.rename_comp]
    rfl

section Expr

private theorem exprDispatch_rename (ρ : Nat → Nat)
    (a : LambdaSSA.Tm Φ) (b : Fin k → LambdaSSA.Tm Φ) :
    (Expr.dispatch a b).rename ρ =
      Expr.dispatch (a.rename ρ) (fun j => (b j).rename (lift ρ)) := by
  induction k generalizing ρ a with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 =>
      simp only [Expr.dispatch, LambdaSSA.Tm.rename, ih, LambdaSSA.Tm.rename_comp, skip_rename]
      rfl

theorem expr_rename (ρ : Nat → Nat) (a : Expr p Φ) :
    (a.rename ρ).expand = a.expand.rename ρ := by
  induction a generalizing ρ <;>
    simp only [Expr.rename, Expr.expand, LambdaSSA.Tm.rename, exprDispatch_rename,
      *]
  case tuple => symm; apply fold_map; intros; rfl
  case inj => symm; apply tag_map <;> intros <;> rfl
  case get => symm; apply field_map <;> intros <;> rfl
  case split => rfl

private theorem exprDispatch_subst (σ : Nat → LambdaSSA.Tm Φ)
    (a : LambdaSSA.Tm Φ) (b : Fin k → LambdaSSA.Tm Φ) :
    (Expr.dispatch a b).subst σ =
      Expr.dispatch (a.subst σ) (fun j => (b j).subst (liftSubst σ)) := by
  induction k generalizing σ a with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 =>
      simp only [Expr.dispatch, LambdaSSA.Tm.subst, ih, LambdaSSA.Tm.subst_rename,
        LambdaSSA.Tm.rename_subst, skip_subst]
      rfl

private theorem exprUp (σ : Nat → Expr p Φ) :
    (fun i => (Expr.up σ i).expand) = liftSubst (fun i => (σ i).expand) := by
  funext i
  cases i with
  | zero => rfl
  | succ j => exact expr_rename Nat.succ (σ j)

theorem expr_subst (σ : Nat → Expr p Φ) (a : Expr p Φ) :
    (a.subst σ).expand = a.expand.subst (fun i => (σ i).expand) := by
  induction a generalizing σ <;>
    simp only [Expr.subst, Expr.expand, LambdaSSA.Tm.subst, exprDispatch_subst,
      exprUp, *]
  case tuple => symm; apply fold_map; intros; rfl
  case inj => symm; apply tag_map <;> intros <;> rfl
  case get => symm; apply field_map <;> intros <;> rfl
  case split => rfl

private theorem exprDispatch_mapInstr (f : Φ → Ψ)
    (a : LambdaSSA.Tm Φ) (b : Fin k → LambdaSSA.Tm Φ) :
    (Expr.dispatch a b).mapInstr f =
      Expr.dispatch (a.mapInstr f) (fun j => (b j).mapInstr f) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 =>
      simp only [Expr.dispatch, LambdaSSA.Tm.mapInstr, ih, LambdaSSA.Tm.mapInstr_rename]

theorem expr_mapInstr (f : Φ → Ψ) (a : Expr p Φ) :
    (a.mapInstr f).expand = a.expand.mapInstr f := by
  induction a <;>
    simp only [Expr.mapInstr, Expr.expand, LambdaSSA.Tm.mapInstr, exprDispatch_mapInstr,
      *]
  case tuple => symm; apply fold_map; intros; rfl
  case inj => symm; apply tag_map <;> intros <;> rfl
  case get => symm; apply field_map <;> intros <;> rfl

end Expr

section Region

private theorem regionDispatch_rename (ρ : Nat → Nat)
    (a : LambdaSSA.Tm Φ) (b : Fin k → LambdaSSA.Region Φ) :
    (Region.dispatch a b).renameVars ρ =
      Region.dispatch (a.rename ρ) (fun j => (b j).renameVars (lift ρ)) := by
  induction k generalizing ρ a with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 =>
      simp only [Region.dispatch, LambdaSSA.Region.renameVars, ih, LambdaSSA.Region.renameVars_comp, skip_rename]
      rfl

theorem region_rename (ρ : Nat → Nat) (a : Region p Φ) :
    (a.rename ρ).expand = a.expand.renameVars ρ := by
  induction a generalizing ρ <;>
    simp only [Region.rename, Region.expand, LambdaSSA.Region.renameVars, regionDispatch_rename,
      expr_rename, *]
  rfl

private theorem regionDispatch_subst (σ : Nat → LambdaSSA.Tm Φ)
    (a : LambdaSSA.Tm Φ) (b : Fin k → LambdaSSA.Region Φ) :
    (Region.dispatch a b).substVars σ =
      Region.dispatch (a.subst σ) (fun j => (b j).substVars (liftSubst σ)) := by
  induction k generalizing σ a with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 =>
      simp only [Region.dispatch, LambdaSSA.Region.substVars, ih, LambdaSSA.Region.substVars_renameVars,
        LambdaSSA.Region.renameVars_substVars, skip_subst]
      rfl

theorem region_subst (σ : Nat → Expr p Φ) (a : Region p Φ) :
    (a.subst σ).expand = a.expand.substVars (fun i => (σ i).expand) := by
  induction a generalizing σ <;>
    simp only [Region.subst, Region.expand, LambdaSSA.Region.substVars, regionDispatch_subst,
      expr_subst, exprUp, *]
  rfl

private theorem regionDispatch_mapInstr (f : Φ → Ψ)
    (a : LambdaSSA.Tm Φ) (b : Fin k → LambdaSSA.Region Φ) :
    (Region.dispatch a b).mapInstr f =
      Region.dispatch (a.mapInstr f) (fun j => (b j).mapInstr f) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 =>
      simp only [Region.dispatch, LambdaSSA.Region.mapInstr, ih, LambdaSSA.Region.mapInstr_renameVars]
      rfl

theorem region_mapInstr (f : Φ → Ψ) (a : Region p Φ) :
    (a.mapInstr f).expand = a.expand.mapInstr f := by
  induction a <;>
    simp only [Region.mapInstr, Region.expand, LambdaSSA.Region.mapInstr, regionDispatch_mapInstr,
      expr_mapInstr, *]

end Region

section Iter

open LetIter.LocallyNameless (Tm)

private theorem iterDispatch_rename (ρ : Fin n → Fin m)
    (a : Tm ν Φ n) (b : Fin k → Tm ν Φ (n + 1)) :
    (Iter.dispatch a b).rename ρ =
      Iter.dispatch (a.rename ρ) (fun j => (b j).rename (Tm.up ρ)) := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 =>
      simp only [Iter.dispatch, Tm.rename, ih, Tm.rename_underBinder]
      rfl

theorem iter_rename (ρ : Fin n → Fin m) (a : Iter p ν Φ n) :
    (a.rename ρ).expand = a.expand.rename ρ := by
  induction a generalizing m <;>
    simp only [Iter.rename, Iter.expand, Tm.rename, iterDispatch_rename,
      *]
  case tuple => symm; apply fold_map; intros; rfl
  case inj => symm; apply tag_map <;> intros <;> rfl
  case get => symm; apply field_map <;> intros <;> rfl

private theorem iterDispatch_subst (σ : Fin n → Tm ν Φ m)
    (a : Tm ν Φ n) (b : Fin k → Tm ν Φ (n + 1)) :
    (Iter.dispatch a b).bsubst σ =
      Iter.dispatch (a.bsubst σ) (fun j => (b j).bsubst (Tm.upSub σ)) := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 =>
      simp only [Iter.dispatch, Tm.bsubst, ih, Tm.bsubst_underBinder]
      rfl

private theorem iterUp (σ : Fin n → Iter p ν Φ m) :
    (fun i => (Iter.up σ i).expand) = Tm.upSub (fun i => (σ i).expand) := by
  funext i
  exact Fin.cases rfl (fun j => iter_rename Fin.succ (σ j)) i

theorem iter_subst (σ : Fin n → Iter p ν Φ m) (a : Iter p ν Φ n) :
    (a.subst σ).expand = a.expand.bsubst (fun i => (σ i).expand) := by
  induction a generalizing m <;>
    simp only [Iter.subst, Iter.expand, Tm.bsubst, iterDispatch_subst,
      iterUp, *]
  case tuple => symm; apply fold_map; intros; rfl
  case inj => symm; apply tag_map <;> intros <;> rfl
  case get => symm; apply field_map <;> intros <;> rfl

private theorem iterDispatch_mapInstr (f : Φ → Ψ)
    (a : Tm ν Φ n) (b : Fin k → Tm ν Φ (n + 1)) :
    (Iter.dispatch a b).mapInstr f =
      Iter.dispatch (a.mapInstr f) (fun j => (b j).mapInstr f) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 =>
      simp only [Iter.dispatch, Tm.mapInstr, ih, Tm.mapInstr_underBinder]

theorem iter_mapInstr (f : Φ → Ψ) (a : Iter p ν Φ n) :
    (a.mapInstr f).expand = a.expand.mapInstr f := by
  induction a <;>
    simp only [Iter.mapInstr, Iter.expand, Tm.mapInstr, iterDispatch_mapInstr,
      *]
  case tuple => symm; apply fold_map; intros; rfl
  case inj => symm; apply tag_map <;> intros <;> rfl
  case get => symm; apply field_map <;> intros <;> rfl

end Iter

end Silmaril.Proofs.SSA.IndexedLambdaSSA
