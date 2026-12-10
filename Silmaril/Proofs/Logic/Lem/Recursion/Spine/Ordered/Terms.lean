module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Targets
import Silmaril.Logic.Lem.Directives.Inline.Thms

public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Proofs
open Core Indreln.Binders

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a b r t : Ty n} {I : TypeModel}
  (data : Hom Data.fragment F) (lists : Hom Lists.fragment F) (M : Model F)
  (hd : M.reduct data = Data.model) (hl : M.reduct lists = Lists.model)

private theorem fold {α β : Type} (xs : List α) :
    xs.foldr (fun x p => (x :: p.1, fun _ k => k x p.1))
      (([], fun z _ => z) : List α × (β → (α → List α → β) → β)) =
      (xs, fun z k => List.casesOn xs z k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih]

include hd hl in
theorem inspect_eval (δ : TyEnv n) (ρ : Env δ Γ) (xs : List (Val δ a))
    (z : Val δ r) (c : Val δ (branch a r)) :
    (inspect data lists a r).eval M δ ρ xs z c = List.casesOn xs z c := by
  simp only [inspect, Term.eval, Term.eval_map, hd, hl, Data.eval_fst, Data.eval_pair,
    Data.eval_snd, Lists.eval_cons, Lists.eval_nil]
  erw [Term.eval_map, hl, Lists.eval_foldr]
  exact congrArg (fun p => p.2 z c) (fold (β := Val δ r) xs)

include hd hl in
theorem dispatch_eval (δ : TyEnv n) (ρ : Env δ Γ)
    (z : Term F Γ (binary a b r)) (c : Term F Γ (branch b (binary a b r)))
    (xs : List (Val δ a)) (ys : List (Val δ b)) :
    (dispatch data lists z c).eval M δ ρ xs ys =
      (List.casesOn ys (z.eval M δ ρ) (c.eval M δ ρ) : Val δ (binary a b r)) xs ys := by
  unfold dispatch
  simp only [Term.eval]
  erw [inspect_eval data lists M hd hl]
  rfl

theorem weaken_eval (δ : TyEnv n) (ρ : Env δ Γ) (u : Term F Fin.elim0 t) :
    (weaken u).eval M δ ρ = u.value M δ := by
  unfold weaken Term.value
  rw [eval_rename]
  exact congrArg _ (funext fun i => i.elim0)

theorem supply_eval (N : Model (F.sum (decl t))) (δ : TyEnv n)
    (c : Term F (rowCtx a t) (.arr a b)) (x : Val δ a) (xs : List (Val δ a)) :
    (supply c).eval N δ (((emptyEnv δ).push x).push xs) =
      c.eval (N.reduct Hom.left) δ (((emptyEnv δ).push (a := .list a) xs).push (N _ (.inr .fresh) δ)) x := by
  have h (ρ : Env δ (stepCtx a)) : (self t).eval N δ ρ = N _ (.inr .fresh) δ :=
    eq_of_heq (Ref.eval_term _ _ N δ _)
  simp only [supply, Term.eval, Directives.Inline.eval_apply, h, Term.eval_map, eval_rename]
  apply congrArg (fun ρ => c.eval (N.reduct Hom.left) δ ρ x)
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun k => k.elim0) j

theorem pair_eval (N : Model (F.sum (decl (binary a b r))))
    (hd : N.reduct (data.comp Hom.left) = Data.model) (hl : N.reduct (lists.comp Hom.left) = Lists.model)
    (z w : Term F (one (binary a b r)) (binary a b r))
    (c : Term F (rowCtx a (binary a b r)) (.arr a (branch b (binary a b r))))
    (δ : TyEnv n) (xs : List (Val δ a)) (ys : List (Val δ b)) :
    (paired data lists z w c).value N δ xs xs ys = pairValue N δ z w c xs ys := by
  cases xs <;> cases ys <;>
    simp only [Arms.value, paired, Term.value, dispatch_eval _ _ N hd hl, pairValue, Term.eval,
      weaken_eval, bindSelf_eval, supply_eval] <;> rfl

theorem constant_eval (pos : Focus a t) (u : Term F (one t) t) (N : Model (F.sum (decl t)))
    (δ : TyEnv n) (xs : List (Val δ a)) :
    (constant pos u).value N δ xs = u.eval (N.reduct Hom.left) δ ((emptyEnv δ).push (N _ (.inr .fresh) δ)) := by
  cases xs <;> simp only [Arms.value, constant, weaken_eval, Term.value, bindSelf_eval] <;> rfl

theorem valid_iff {v s src ps} {a t : Ty ps.length} (k : Template v s src ps a t)
    (N : Model (v.frag.sum (decl t)))
    (hd : N.reduct (v.data.comp Hom.left) = Data.model) (hl : N.reduct (v.lists.comp Hom.left) = Lists.model) :
    k.arms.Valid N ↔ k.Equations N := by
  cases k with
  | whole pos e h u =>
    change (∀ δ xs, pos.At xs _ ((constant pos u).value N δ xs)) ↔ _
    simp only [constant_eval, Template.Equations]
    exact ⟨fun h δ => pos.at_ext (h δ), fun h δ xs => by rw [← h δ]; exact pos.at_refl _ _⟩
  | pair d z w c shared =>
    change (∀ δ xs, N _ (.inr .fresh) δ xs = (paired _ _ z w c).value N δ xs xs) ↔ _
    exact ⟨fun h δ xs ys => (congrFun (h δ xs) ys).trans (pair_eval _ _ N hd hl z w c δ xs ys),
      fun h δ xs => funext fun ys => (h δ xs ys).trans (pair_eval _ _ N hd hl z w c δ xs ys).symm⟩

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Proofs
