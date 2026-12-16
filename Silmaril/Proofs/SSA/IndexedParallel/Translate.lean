module

public import Silmaril.SSA.IndexedParallel.Syntax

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
variable {p : Profile}

theorem expand_quote (p : Profile) (a : Expr P Γ β A) : (Term.quote p a).expand = a := by
  rcases a with ⟨_, d⟩
  induction d with
  | fv | bv | unit => rfl
  | op _ ih => exact congrArg (Expr.op _) ih
  | let₁ _ _ ih ik => exact congrArg₂ Expr.let₁ ih ik
  | pair _ _ ih ik => exact congrArg₂ Expr.pair ih ik
  | let₂ _ _ ih ik => exact congrArg₂ Expr.let₂ ih ik
  | inl _ ih => exact congrArg Expr.inl ih
  | inr _ ih => exact congrArg Expr.inr ih
  | case _ _ _ ih ik il => exact congr (congrArg₂ Expr.case ih ik) il
  | abort _ ih => exact congrArg Expr.abort ih
  | iter _ _ ih ik => exact congrArg₂ Expr.iter ih ik
  | par _ _ ih ik => exact congrArg₂ Expr.par ih ik

private theorem expand_cast (a : Term p P Γ β A) (h : A = B) :
    (a.cast h).expand = a.expand.cast h := by cases h; rfl

private theorem expand_relabel (σ : P ⟶ Q) (f : P.Instr) (a : Term p Q Γ β (instrSrc f)) :
    (Term.relabelOp σ f a).expand = Expr.relabelOp σ f a.expand := by
  simp only [Term.relabelOp, expand_cast, Term.expand, Expr.relabelOp]

theorem expand_map (σ : P ⟶ Q) (a : Term p P Γ β A) :
    (a.map σ).expand = a.expand.map σ := by
  induction a with
  | fv | bv => rfl
  | op f a ih => exact (expand_relabel σ f _).trans (congrArg (Expr.relabelOp σ f) ih)
  | let₁ _ _ ih ik => exact congrArg₂ Expr.let₁ ih ik
  | tuple _ X _ ih => exact (congrArg (serial X) (funext ih)).trans (map_serial σ X _).symm
  | letTuple _ X _ _ ih ik => exact (congrArg₂ (letTuple X) ih ik).trans (map_letTuple σ X _ _).symm
  | tag _ X i _ ih => exact (congrArg (tag X i) ih).trans (map_tag σ X i _).symm
  | switch _ X _ _ ih ik =>
    exact (congrArg₂ (dispatch X) ih (funext ik)).trans (map_dispatch σ X _ _).symm
  | iter _ _ ih ik => exact congrArg₂ Expr.iter ih ik
  | par _ X _ ih => exact (congrArg (gather X) (funext ih)).trans (map_gather σ X _).symm
  | bindPar _ X _ _ ih ik =>
    exact (congrArg₂ (letPar X) (funext ih) ik).trans (map_letPar σ X _ _).symm

private theorem quote_cast (p : Profile) (a : Expr P Γ β A) (h : A = B) :
    Term.quote p (a.cast h) = (Term.quote p a).cast h := by cases h; rfl

private theorem quote_op (p : Profile) (f : P.Instr) (a : Expr P Γ β (instrSrc f)) :
    Term.quote p (a.op f) = .op f (Term.quote p a) := rfl

private theorem quote_relabel (p : Profile) (σ : P ⟶ Q) (f : P.Instr)
    (a : Expr Q Γ β (instrSrc f)) :
    Term.quote p (Expr.relabelOp σ f a) = Term.relabelOp σ f (Term.quote p a) := by
  simp only [Expr.relabelOp, quote_cast, quote_op, Term.relabelOp]

private theorem map_par₂ (σ : P ⟶ Q) (a : Term p P Γ β A) (b : Term p P Γ β B) :
    (a.par₂ b).map σ = (a.map σ).par₂ (b.map σ) := by
  apply congrArg (Term.par p.pair (Fin.cons A (fun _ => B)))
  funext i
  cases i using Fin.cases <;> rfl

private theorem map_unit (σ : P ⟶ Q) :
    (Term.unit : Term p P Γ β unit).map σ = Term.unit := by
  apply congrArg (Term.tuple p.nil Fin.elim0)
  funext i
  exact i.elim0

private theorem map_pair (σ : P ⟶ Q) (a : Term p P Γ β A) (b : Term p P Γ β B) :
    (a.pair b).map σ = (a.map σ).pair (b.map σ) := by
  apply congrArg (Term.tuple p.pair (Fin.cons A (fun _ => B)))
  funext i
  cases i using Fin.cases <;> rfl

private theorem map_case (σ : P ⟶ Q) (a : Term p P Γ β (coprod A B))
    (l : Term p P Γ (.snoc β A) C) (r : Term p P Γ (.snoc β B) C) :
    (a.case l r).map σ = (a.map σ).case (l.map σ) (r.map σ) := by
  apply congrArg (Term.switch p.pair (Fin.cons A (fun _ => B)) (a.map σ))
  funext i
  cases i using Fin.cases <;> rfl

private theorem map_abort (σ : P ⟶ Q) (a : Term p P Γ β empty) :
    (a.abort (A := A)).map σ = (a.map σ).abort := by
  apply congrArg (Term.switch p.nil Fin.elim0 (a.map σ))
  funext i
  exact i.elim0

theorem quote_map (p : Profile) (σ : P ⟶ Q) (a : Expr P Γ β A) :
    Term.quote p (a.map σ) = (Term.quote p a).map σ := by
  rcases a with ⟨_, d⟩
  induction d with
  | fv | bv => rfl
  | unit => exact (map_unit σ).symm
  | op _ ih => exact (quote_relabel p σ _ _).trans (congrArg (Term.relabelOp σ _) ih)
  | let₁ _ _ ih ik => exact congrArg₂ Term.let₁ ih ik
  | pair _ _ ih ik => exact (congrArg₂ Term.pair ih ik).trans (map_pair σ _ _).symm
  | let₂ _ _ ih ik => exact congrArg₂ Term.let₂ ih ik
  | inl _ ih => exact congrArg Term.inl ih
  | inr _ ih => exact congrArg Term.inr ih
  | case _ _ _ ih ik il =>
    exact (congr (congrArg₂ Term.case ih ik) il).trans (map_case σ _ _ _).symm
  | abort _ ih => exact (congrArg Term.abort ih).trans (map_abort σ _).symm
  | iter _ _ ih ik => exact congrArg₂ Term.iter ih ik
  | par _ _ ih ik => exact (congrArg₂ Term.par₂ ih ik).trans (map_par₂ σ _ _).symm

theorem expand_slot (X : Fin k → τ) (i : Fin k) :
    (Term.slot (p := p) (P := P) (Γ := Γ) β X i).expand = field β X i := by
  simp only [Term.slot, Term.expand, expand_cast, field]

theorem indexed_not_injective (P : InstrSig τ ε) (Γ : Ctx ν τ) (β : BoundCtx τ n) :
    ¬ Function.Injective (Term.expand : Term .indexed P Γ β unit → Expr P Γ β unit) := by
  intro h
  let e : Term .indexed P Γ β unit := .unit
  let f : Term .indexed P Γ β unit := .par (.indexed (.inl rfl)) (fun _ : Fin 1 => unit) (fun _ => e)
  have eq : f = e := h rfl
  dsimp only [e, f] at eq
  contradiction

end Proofs
end Silmaril.SSA.IndexedParallel
