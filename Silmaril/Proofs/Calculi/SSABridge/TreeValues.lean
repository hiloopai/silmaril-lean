module

public import Silmaril.Proofs.Calculi.SSABridge.TreeBinders

public section

namespace Silmaril.Calculi.SSABridge.Parallel.Proofs

open Isotope (BoundCtx)
open Isotope.Semantics Isotope.LetParIter
open Isotope.Parallel (Derivation)
open SSA (Tree)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)

section Native

set_option backward.isDefEq.respectTransparency false

variable {Φ : Type} [HasTy Φ (Ty S.Base)] (J : InstructionModel (Ty.denote I.base) Φ I.T)
variable {n : Nat} {β : BoundCtx (Ty S.Base) n} {X Y Z : Ty S.Base}
  {a b : Tm Empty Φ n} {c d : Tm Empty Φ (n + 1)} {e : Tm Empty Φ (n + 2)}
  (ρ : BoundEnv (Ty.denote I.base) β)

theorem eval_bv (i : Fin n) : evalWith I J (.bv (i := i)) ρ = Tree.ret (ρ i) :=
  eval_bv_cast I J i rfl ρ

theorem eval_op (f : Φ) (da : Derivation Φ .nil β a (instrSrc f)) :
    evalWith I J (.op (f := f) da) ρ = Tree.bind (evalWith I J da ρ) (J.eval f) := by
  rw [evalWith, Derivation.denote]
  rfl

theorem eval_let (da : Derivation Φ .nil β a X)
    (dc : Derivation Φ .nil (.snoc β X) c Y) :
    evalWith I J (.let₁ da dc) ρ = Tree.bind (evalWith I J da ρ) (fun x => evalWith I J dc (ρ.snoc x)) := by
  rw [evalWith, Derivation.denote]
  rfl

theorem eval_pair (da : Derivation Φ .nil β a X) (db : Derivation Φ .nil β b Y) :
    evalWith I J (.pair da db) ρ = Tree.bind (evalWith I J da ρ) (fun x =>
      Tree.bind (evalWith I J db ρ) (fun y => Tree.ret (x, y))) := by
  rw [evalWith, Derivation.denote]
  rfl

theorem eval_split (da : Derivation Φ .nil β a (.product X Y))
    (de : Derivation Φ .nil (.snoc (.snoc β X) Y) e Z) :
    evalWith I J (.let₂ da de) ρ =
      Tree.bind (evalWith I J da ρ) (fun p => evalWith I J de ((ρ.snoc p.1).snoc p.2)) := by
  rw [evalWith, Derivation.denote]
  rfl

theorem eval_inl (da : Derivation Φ .nil β a X) :
    evalWith I J (.inl (h := hasCase) (B := Y) da) ρ =
      Tree.bind (evalWith I J da ρ) (fun x => Tree.ret (.inl x)) := by
  rw [evalWith, Derivation.denote]
  rfl

theorem eval_inr (db : Derivation Φ .nil β b Y) :
    evalWith I J (.inr (h := hasCase) (A := X) db) ρ =
      Tree.bind (evalWith I J db ρ) (fun y => Tree.ret (.inr y)) := by
  rw [evalWith, Derivation.denote]
  rfl

theorem eval_case (da : Derivation Φ .nil β a (.coprod X Y))
    (dc : Derivation Φ .nil (.snoc β X) c Z) (dd : Derivation Φ .nil (.snoc β Y) d Z) :
    evalWith I J (.case (h := hasCase) da dc dd) ρ =
      Tree.bind (evalWith I J da ρ) (Sum.elim (fun x => evalWith I J dc (ρ.snoc x))
        (fun y => evalWith I J dd (ρ.snoc y))) := by
  rw [evalWith, Derivation.denote]
  refine congrArg (Tree.bind (evalWith I J da ρ)) ?_
  funext e
  cases e <;> rfl

theorem eval_iter (da : Derivation Φ .nil β a X)
    (dc : Derivation Φ .nil (.snoc β X) c (.coprod Y X)) :
    evalWith I J (.iter (h := rfl) da dc) ρ =
      Tree.bind (evalWith I J da ρ) (Tree.dagger (fun x => evalWith I J dc (ρ.snoc x))) := by
  rw [evalWith, Derivation.denote]
  change Tree.bind (evalWith I J da ρ) (Tree.dagger (fun x => Tree.bind (evalWith I J dc (ρ.snoc x)) Tree.ret)) = _
  simp only [Tree.bind_ret]

theorem eval_par (da : Derivation Φ .nil β a X) (db : Derivation Φ .nil β b Y) :
    evalWith I J (.par da db) ρ = I.sch.inter (evalWith I J da ρ) (evalWith I J db ρ) := by
  rw [evalWith, Derivation.denote]
  exact Tree.bind_ret _

end Native

section Carriers

variable {A B : S.Ty} {X X' Y Y' : Type}

private theorem cast_pair (h : X = X') (k : Y = Y') (x : X) (y : Y) :
    cast (congrArg₂ Prod h k) (x, y) = (cast h x, cast k y) := by cases h; cases k; rfl

private theorem cast_inl (h : X = X') (k : Y = Y') (x : X) :
    cast (congrArg₂ Sum h k) (.inl x) = .inl (cast h x) := by cases h; cases k; rfl

private theorem cast_inr (h : X = X') (k : Y = Y') (y : Y) :
    cast (congrArg₂ Sum h k) (.inr y) = .inr (cast k y) := by cases h; cases k; rfl

theorem pack_pair (x : I.ty A) (y : I.ty B) :
    pack I (A := .prod A B) (x, y) = (pack I x, pack I y) :=
  cast_pair (carrier I A) (carrier I B) x y

theorem pack_inl (x : I.ty A) :
    pack I (A := .sum A B) (.inl x) = Sum.inl (pack I x) :=
  cast_inl (carrier I A) (carrier I B) x

theorem pack_inr (y : I.ty B) :
    pack I (A := .sum A B) (.inr y) = Sum.inr (pack I y) :=
  cast_inr (carrier I A) (carrier I B) y

private theorem cast_ret (h : X = Y) (x : X) :
    cast (congrArg I.T h) (Tree.ret x) = Tree.ret (cast h x) := by cases h; rfl

theorem pack_ret (x : I.ty A) : packTree I (Tree.ret x) = Tree.ret (pack I x) :=
  cast_ret I (carrier I A) x

theorem eval_pure (p : S.POp) (x : I.ty (S.psrc p)) :
    (instructions I).eval (.pure p) (pack I x) = Tree.ret (pack I (I.pop p x)) := by
  simp [instructions, pack]
  rfl

theorem eval_imp (f : S.EOp) (x : I.ty (S.esrc f)) :
    (instructions I).eval (.imp f) (pack I x) = packTree I (I.act f x) := by
  simp [instructions, pack]
  rfl

end Carriers

variable {Γ : SSA.Ctx S} {A : S.Ty}

private theorem read_index (x : SSA.Var Γ A) (γ : I.env Γ) :
    lookup_index x ▸ environment I γ (index x) = pack I (I.var x γ) := by
  induction x with
  | z => rfl
  | s x ih => exact ih γ.1

private theorem derive_var {n : Nat} {β : BoundCtx (Ty S.Base) n} {X : Ty S.Base}
    (i : Fin n) (h : β.get i = X) :
    Isotope.LetParIter.derivation (h ▸ (Isotope.LetIter.LocallyNameless.Derivation.bv
      (Γ := .nil) (β := β) (Φ := Op S) (ι := i) (ν := Empty))) = h ▸ Derivation.bv := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem evaluate_value (v : SSA.Tm S .pure Γ A) (γ : I.env Γ) :
    evaluate I (parDerivation v) (environment I γ) = Tree.ret (pack I (I.val v γ)) := by
  induction Γ, A, v using SSA.Tm.up.induct <;>
    simp only [evaluate, parDerivation, SSABridge.derivation, Isotope.LetParIter.derivation, SSA.Ref.Model.val] at *
  · rw [derive_var, eval_bv_cast, read_index]
  · rename_i _ _ _ ih
    rw [eval_op, ih, Tree.ret_bind, eval_pure]
  · rename_i _ _ ih ik
    rw [eval_let, ih, Tree.ret_bind]
    exact ik (_, _)
  · rw [evalWith, Derivation.denote]
    rfl
  · rename_i _ _ ih ik
    rw [eval_pair, ih, ik, Tree.ret_bind, Tree.ret_bind, pack_pair]
  · rename_i v w ih ik
    rw [eval_split, ih, Tree.ret_bind, pack_pair I (I.val v γ).1 (I.val v γ).2]
    exact ik ((_, _), _)
  · rename_i _ ih
    rw [eval_inl, ih, Tree.ret_bind, pack_inl]
  · rename_i _ ih
    rw [eval_inr, ih, Tree.ret_bind, pack_inr]
  · rename_i v w z ih ik il
    rw [eval_case, ih, Tree.ret_bind]
    cases I.val v γ with
    | inl a => rw [pack_inl]; exact ik (γ, a)
    | inr b => rw [pack_inr]; exact il (γ, b)
  · rename_i v _
    exact (I.val v γ).elim

end Silmaril.Calculi.SSABridge.Parallel.Proofs
