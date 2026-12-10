module

public import Silmaril.Logic.Lem.Recursion.Spine.Fold
import Silmaril.Logic.Lem.Core.Library.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Terms

public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Proofs

open Core Indreln.Binders

variable {n : Nat} {F : Fragment} {a t : Ty n} {I : TypeModel} (M : Model F) (δ : TyEnv n)

private theorem close (p : Focus a t) {d : Nat} {Γ : Ctx n d}
    (u : Term F Γ (.arr (.list a) t)) (ρ : Env δ Γ) :
    (p.close u).eval M δ ρ = p.diagonal (u.eval M δ ρ) := by
  induction p generalizing d with
  | here =>
    apply funext
    intro xs
    simp only [Focus.close, Focus.diagonal, Term.eval, eval_rename]
    rfl
  | next b r ih =>
    apply funext
    intro x
    simp only [Focus.close, Focus.diagonal, Term.eval, ih, eval_rename]
    rfl

variable {e : Arms F a t} (q : Compiled e) (data : Hom Data.fragment F) (lists : Hom Lists.fragment F)
    (hd : M.reduct data = Data.model) (hl : M.reduct lists = Lists.model)

private def shared (xs : List (Val δ a)) : {t : Ty n} → Focus a t → Val δ t → Val δ t
  | _, .here _, f => fun _ => f xs
  | _, .next .., f => f

private theorem eval_share (p : Focus a t) {d : Nat} {Γ : Ctx n d}
    (xs : Term F Γ (.list a)) (f : Term F Γ t) (ρ : Env δ Γ) :
    (p.share xs f).eval M δ ρ = shared δ (xs.eval M δ ρ) p (f.eval M δ ρ) := by
  cases p <;> rfl

private theorem share_at (xs : List (Val δ a)) (p : Focus a t) (u f : Val δ t)
    (h : p.At xs u f) : p.At xs u (shared δ xs p f) := by
  cases p <;> exact h

private theorem share_step (x : Val δ a) (xs : List (Val δ a)) :
    let ρ := ((emptyEnv δ).push x).push (a := .list a) xs
    let f := q.table M δ xs
    q.step.eval M δ (ρ.push (shared δ xs e.pos f)) = q.step.eval M δ (ρ.push f) := by
  intro ρ f
  let N := M.sum (q.implementation M)
  have ok := at_diagonal e.pos (q.table M δ) xs
  have h := q.cons.eval N (ρ.push f) ok
  have k := q.cons.eval N (ρ.push (shared δ xs e.pos f)) (share_at δ xs e.pos _ f ok)
  exact k.symm.trans h

include hd hl

private theorem fold (xs : List (Val δ a)) :
    (q.fold data lists).eval M δ (emptyEnv δ) xs = (xs, q.table M δ xs) := by
  have sol : q.group.Solves M (q.group.evalStructural q.checked M δ) := by
    rw [q.group.evalStructural_eq]
    exact (q.group.structural_total q.checked M δ).solves
  simp only [Compiled.fold, Term.eval]
  erw [Term.eval_map, hl, Lists.eval_foldr]
  induction xs with
  | nil =>
    simp only [Compiled.seed, Term.eval, Term.eval_map, hd, hl, Data.eval_pair, Lists.eval_nil]
    exact congrArg (Prod.mk []) (congrFun sol ⟨0, []⟩)
  | cons x xs ih =>
    erw [List.foldr_cons, ih]
    simp only [Compiled.roll, Term.eval, eval_share, Term.eval_map, hd, hl, Data.eval_pair, Data.eval_fst,
      Data.eval_snd, Lists.eval_cons, eval_rename]
    exact congrArg (Prod.mk (x :: xs)) ((share_step M δ q x xs).trans (congrFun sol ⟨0, x :: xs⟩))

theorem body :
    (q.body data lists).value M δ = q.implementation M _ .fresh δ := by
  simp only [Term.value, Compiled.body, close, Term.eval, Term.eval_map, hd, Data.eval_snd, eval_rename]
  apply congrArg e.pos.diagonal
  funext xs
  exact congrArg Prod.snd (fold M δ q data lists hd hl xs)

end Silmaril.Logic.Lem.Recursion.Spine.Proofs
