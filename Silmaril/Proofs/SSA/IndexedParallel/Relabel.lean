module

public import Silmaril.SSA.IndexedParallel.Defs

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

namespace Proofs
variable {m : Nat} {δ : BoundCtx τ m}

theorem map_cast (σ : P ⟶ Q) (e : Expr P Γ β A) (h : A = B) :
    (e.cast h).map σ = (e.map σ).cast h := by cases h; rfl

theorem rename_cast (r : BoundCtx.Renaming β δ) (e : Expr P Γ β A) (h : A = B) :
    rename r (e.cast h) = (rename r e).cast h := by cases h; rfl

private theorem rename_op (r : BoundCtx.Renaming β δ) (f : P.Instr)
    (e : Expr P Γ β (instrSrc f)) :
    rename r (e.op f) = (rename r e).op f := rfl

private theorem rename_relabel (σ : P ⟶ Q) (r : BoundCtx.Renaming β δ) (f : P.Instr)
    (e : Expr Q Γ β (instrSrc f)) :
    rename r (Expr.relabelOp σ f e) = Expr.relabelOp σ f (rename r e) := by
  simp only [Expr.relabelOp, rename_cast, rename_op]

private theorem map_bv (σ : P ⟶ Q) (i : Fin n) (h : β.get i = A) :
    Expr.map σ ⟨.bv i, h ▸ .bv⟩ = (⟨.bv i, h ▸ .bv⟩ : Expr Q Γ β A) := by cases h; rfl

theorem map_rename (σ : P ⟶ Q) (r : BoundCtx.Renaming β δ) (e : Expr P Γ β A) :
    (rename r e).map σ = rename r (e.map σ) := by
  rcases e with ⟨_, d⟩
  induction d generalizing m with
  | fv | unit => rfl
  | bv => exact map_bv σ _ (r.typed _)
  | op _ ih =>
    exact (congrArg (Expr.relabelOp σ _) (ih r)).trans (rename_relabel σ r _ _).symm
  | pair _ _ ih ik => exact congrArg₂ Expr.pair (ih r) (ik r)
  | par _ _ ih ik => exact congrArg₂ Expr.par (ih r) (ik r)
  | let₁ _ _ ih ik => exact congrArg₂ Expr.let₁ (ih r) (ik (r.up _))
  | let₂ _ _ ih ik => exact congrArg₂ Expr.let₂ (ih r) (ik ((r.up _).up _))
  | inl _ ih => exact congrArg Expr.inl (ih r)
  | inr _ ih => exact congrArg Expr.inr (ih r)
  | abort _ ih => exact congrArg Expr.abort (ih r)
  | case _ _ _ ih ik il => exact congr (congrArg₂ Expr.case (ih r) (ik (r.up _))) (il (r.up _))
  | iter _ _ ih ik => exact congrArg₂ Expr.iter (ih r) (ik (r.up _))

theorem map_gather (σ : P ⟶ Q) (X : Fin k → τ) (e : Branches P Γ β X) :
    (gather X e).map σ = gather X (fun i => (e i).map σ) := by
  induction k using Nat.twoStepInduction with
  | zero | one => rfl
  | more k _ ih => exact congrArg (Expr.par ((e 0).map σ)) (ih _ _)

theorem map_unpack (σ : P ⟶ Q) (X : Fin k → τ) (b : Expr P Γ (scope β X).2 B) :
    (unpack β X b).map σ = unpack β X (b.map σ) := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => exact map_rename σ _ b
  | one => rfl
  | more k _ ih =>
    let r := BoundCtx.Renaming.underTwoBinders β (result X) (X 0) (result (Fin.tail X))
    exact congrArg (Expr.let₂ ⟨_, LetParIter.Typing.newest⟩)
      ((map_rename σ r _).trans (congrArg (rename r) (ih (Fin.tail X) b)))

theorem map_letPar (σ : P ⟶ Q) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) :
    (letPar X e b).map σ = letPar X (fun i => (e i).map σ) (b.map σ) := by
  match k with
  | 0 | 1 => rfl
  | _+2 => exact congrArg₂ Expr.let₂ (map_gather σ X e) (map_unpack σ (Fin.tail X) b)

end Proofs
end Silmaril.SSA.IndexedParallel
