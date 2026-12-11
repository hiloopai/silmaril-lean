module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Targets
import Silmaril.Logic.Lem.Directives.Inline.Thms
import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Thms
import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded.Thms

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

include hd hl in
private theorem dispatchAt_eval (p : Focus b t) (δ : TyEnv n) (ρ : Env δ Γ)
    (z : Term F Γ t) (c : Term F Γ (branch b t)) :
    (dispatchAt data lists p z c).eval M δ ρ =
      p.diagonal (fun ys => List.casesOn ys (z.eval M δ ρ) (c.eval M δ ρ)) := by
  simp only [dispatchAt, Term.eval, Focus.close_eval]
  apply congrArg p.diagonal
  funext ys
  erw [inspect_eval data lists M hd hl]
  rfl

include hd hl in
theorem dispatch_eval (δ : TyEnv n) (ρ : Env δ Γ)
    (z : Term F Γ (binary a b r)) (c : Term F Γ (branch b (binary a b r)))
    (xs : List (Val δ a)) (ys : List (Val δ b)) :
    (dispatch data lists z c).eval M δ ρ xs ys =
      (List.casesOn ys (z.eval M δ ρ) (c.eval M δ ρ) : Val δ (binary a b r)) xs ys := by
  unfold dispatch
  rw [dispatchAt_eval data lists M hd hl]
  rfl

private theorem matrix_eval (N : Model (F.sum (decl t)))
    (hd : N.reduct (data.comp Hom.left) = Data.model) (hl : N.reduct (lists.comp Hom.left) = Lists.model)
    (l : Focus a t) (r : Focus b t) (nn nc cn : Term F (one t) t)
    (cc : Term F (rowCtx a t) (.arr a (branch b t))) (δ : TyEnv n) (xs : List (Val δ a)) :
    (matrix data lists l r nn nc cn cc).value N δ xs = r.diagonal (matrixValue N δ nn nc cn cc xs) := by
  cases xs <;> simp only [matrix, Arms.value, Term.value, dispatchAt_eval _ _ N hd hl] <;>
    apply congrArg r.diagonal <;> funext ys <;> cases ys <;>
    simp only [matrixValue, Term.value, Term.eval, weaken_eval, bindSelf_eval, supply_eval] <;> rfl

theorem pair_eval (N : Model (F.sum (decl (binary a b r))))
    (hd : N.reduct (data.comp Hom.left) = Data.model) (hl : N.reduct (lists.comp Hom.left) = Lists.model)
    (z w : Term F (one (binary a b r)) (binary a b r))
    (c : Term F (rowCtx a (binary a b r)) (.arr a (branch b (binary a b r))))
    (δ : TyEnv n) (xs : List (Val δ a)) (ys : List (Val δ b)) :
    (paired data lists z w c).value N δ xs xs ys = pairValue N δ z w c xs ys := by
  unfold paired
  rw [matrix_eval _ _ N hd hl]
  cases xs <;> cases ys <;> rfl

theorem constant_eval (pos : Focus a t) (u : Term F (one t) t) (N : Model (F.sum (decl t)))
    (δ : TyEnv n) (xs : List (Val δ a)) :
    (constant pos u).value N δ xs = u.eval (N.reduct Hom.left) δ ((emptyEnv δ).push (N _ (.inr .fresh) δ)) := by
  cases xs <;> simp only [Arms.value, constant, weaken_eval, Term.value, bindSelf_eval] <;> rfl

private theorem pull_push {d l} {Γ : Ctx n d} {Δ : Ctx n l}
    (r : Ren Γ Δ) (δ : TyEnv n) (ρ : Env δ Δ) (v : Val δ b) :
    (r.push b).pull (ρ.push v) = (r.pull ρ).push v := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem pull_empty (δ : TyEnv n) (ρ : Env δ (one b)) :
    (Directives.Inline.shift Fin.elim0 b).pull ρ = emptyEnv δ :=
  funext fun i => i.elim0

private def largeEnv (δ : TyEnv n) (f : Val δ t) (x y : Val δ a) (ys : List (Val δ a)) : Env δ (fullCtx a t) :=
  (((((emptyEnv δ).push (a := .list a) (y :: ys)).push f).push x).push y).push ys

private theorem long_eval {v : Elaboration.Frame} (c : Long v a t)
    (M : Model v.frag) (ok : Constructor c.op.sym M) (δ : TyEnv n)
    (f : Val δ t) (x y : Val δ a) (ys : List (Val δ a)) :
    c.reduced.eval M δ (largeEnv δ f x y ys) =
      (rename (insertTail a t) c.source).eval M δ (largeEnv δ f x y ys) := by
  apply Eq.symm
  apply c.same I M δ
  change M Cons.scheme c.op.sym (fun _ => a.denote δ) y ys = y :: ys
  erw [ok]
  rfl

private theorem nested_eval (N : Model (F.sum (decl (unary a b))))
    (hd : N.reduct (data.comp Hom.left) = Data.model) (hl : N.reduct (lists.comp Hom.left) = Lists.model)
    (z : Term F (one (unary a b)) (unary a b)) (s : Term F (one (unary a b)) (.arr a (unary a b)))
    (c : Term F (longCtx a (unary a b)) (unary a b)) (r : Term F (fullCtx a (unary a b)) (unary a b))
    (δ : TyEnv n) (xs : List (Val δ a))
    (eq : ∀ f x y ys, r.eval (N.reduct Hom.left) δ (largeEnv δ f x y ys) =
      (rename (insertTail a _) c).eval (N.reduct Hom.left) δ (largeEnv δ f x y ys)) :
    (nested data lists z s r).value N δ xs xs = nestedValue N δ z s c xs := by
  cases xs with
  | nil => exact congrFun (bindSelf_eval z N δ (emptyEnv δ)) []
  | cons x xs =>
    simp only [nested, Arms.value, Term.eval]
    erw [inspect_eval _ _ N hd hl]
    cases xs with
    | nil =>
      simp only [supply_eval, eval_rename, pull_push, pull_empty]
      rfl
    | cons y ys =>
      simp only [supply_eval, Term.eval]
      change r.eval _ δ (largeEnv δ (N _ (.inr .fresh) δ) x y ys) (x :: y :: ys) = _
      rw [eq]
      simp only [insertTail, eval_rename, largeEnv, nestedValue]
      erw [pull_push, pull_push, pull_push, pull_push, pull_empty]

namespace Qualified
open Ordered.Qualified
variable {v : Elaboration.Frame} {s src ps} {a b t : Ty ps.length} {slot : Slot v s src ps t}
  (N : Model (v.frag.sum (decl slot.type))) (δ : TyEnv ps.length) (dm : Val δ slot.dict)

private theorem base_eq (z : Base v.frag slot.dict t) :
    (base z).eval (N.reduct Hom.left) δ ((emptyEnv δ).push (N _ (.inr .fresh) δ)) dm = small N δ dm z := by
  simp only [base, Term.eval, Directives.Inline.eval_subst, small]
  apply congrArg
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i

private theorem single_eq (pos : Focus a t) (shadow : Bool)
    (c : Ordered.Qualified.Step v.frag a slot.dict t (.arr a (pos.stepType shadow)))
    (x : Val δ a) (xs : List (Val δ a)) :
    (single pos shadow c).eval (N.reduct Hom.left) δ (((emptyEnv δ).push (a := .list a) xs).push (N _ (.inr .fresh) δ)) x dm =
      pos.restoreValue shadow (large N δ dm c xs x) := by
  simp only [single, Term.eval, Focus.restore_eval, Directives.Inline.eval_subst, large]
  apply congrArg (fun ρ => pos.restoreValue shadow (c.eval (N.reduct Hom.left) δ ρ x))
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun z => z.elim0) k) j) i

private theorem both_eq (c : Ordered.Qualified.Step v.frag a slot.dict t (.arr a (branch b t)))
    (x : Val δ a) (xs : List (Val δ a)) (y : Val δ b) (ys : List (Val δ b)) :
    (both c).eval (N.reduct Hom.left) δ (((emptyEnv δ).push (a := .list a) xs).push (N _ (.inr .fresh) δ))
      x y ys dm = large N δ dm c xs x y ys := by
  simp only [both, Term.eval, Directives.Inline.eval_subst, large]
  apply congrArg (fun ρ => c.eval (N.reduct Hom.left) δ ρ x y ys)
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun z => z.elim0) k) j) i

theorem step_eq (c : Clauses slot a) (hd : N.reduct (v.data.comp Hom.left) = Data.model)
    (hl : N.reduct (v.lists.comp Hom.left) = Lists.model) (xs : List (Val δ a)) :
    c.arms.value N δ xs dm = c.selected N δ dm xs := by
  cases c with
  | whole pos rhs shape z =>
    exact (congrFun (constant_eval (.next _ pos) (base z) N δ xs) dm).trans (base_eq N δ dm z)
  | singleton pos first p z u c =>
    cases xs with
    | nil => exact (congrFun (bindSelf_eval (base z) N δ (emptyEnv δ)) dm).trans (base_eq N δ dm z)
    | cons x xt =>
      simp only [Clauses.arms, Arms.value, chooseShort, Term.eval]
      erw [inspect_eval _ _ N hd hl]
      cases xt with
      | nil =>
        change (supply (single pos false (underTail (slot := slot) u))).eval N δ
          (((emptyEnv δ).push x).push []) dm = _
        erw [supply_eval, single_eq]
        simp only [Focus.restoreValue, large, Clauses.selected, underTail]
        erw [eval_rename]
        apply congrArg (fun ρ => u.eval (N.reduct Hom.left) δ ρ x)
        funext i
        exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
      | cons y ys =>
        exact (congrFun (supply_eval N δ (single pos p.shadow c) x (y :: ys)) dm).trans
          (single_eq N δ dm pos p.shadow c x (y :: ys))
  | list pos p sep z step =>
    cases xs with
    | nil => exact (congrFun (bindSelf_eval (base z) N δ (emptyEnv δ)) dm).trans (base_eq N δ dm z)
    | cons x xt =>
      exact (congrFun (supply_eval N δ (single pos p.reuses step) x xt) dm).trans
        (single_eq N δ dm pos p.reuses step x xt)
  | matrix l r p nn nc cn cc shared =>
    simp only [Clauses.arms, matrix_eval _ _ N hd hl, Focus.diagonal, Clauses.selected]
    apply congrArg r.diagonal
    funext ys
    cases xs <;> cases ys <;> first | exact base_eq N δ dm _ | exact both_eq N δ dm _ _ _ _ _

theorem valid_iff (c : Clauses slot a) (hd : N.reduct (v.data.comp Hom.left) = Data.model)
    (hl : N.reduct (v.lists.comp Hom.left) = Lists.model) : c.arms.Valid N ↔ c.Equations N := by
  have pos : c.arms.pos = .next slot.dict c.focus := by cases c <;> rfl
  unfold Arms.Valid
  rw [pos]
  simp only [Focus.At, step_eq N _ _ c hd hl]
  exact ⟨fun h δ dm xs => h δ xs dm, fun h δ xs dm => h δ dm xs⟩

end Qualified

section
variable {v : Elaboration.Frame} {s : Elaboration.Scope} {src : Source.Binding}
    {ps : List String} {a b t : Ty ps.length} (k : Boundary.Rows v s src ps a b t)
    (N : Model (v.frag.sum (decl t)))
    (hdN : N.reduct (v.data.comp Hom.left) = Data.model) (hlN : N.reduct (v.lists.comp Hom.left) = Lists.model)

include hdN hlN in
private theorem boundary_value (δ : TyEnv ps.length) (xs : List (Val δ a)) :
    k.original.value N δ xs = k.right.diagonal (k.value N δ xs) := by
  cases xs <;> simp only [Boundary.Rows.original, Boundary.dispatch, Boundary.Rows.inner,
    Arms.value, Term.value, dispatchAt_eval _ _ N hdN hlN] <;>
    apply congrArg k.right.diagonal <;> funext ys <;> cases ys <;>
    simp only [Boundary.Rows.value, Term.eval, bindSelf_eval, supply_eval] <;> first | rfl | exact supply_eval N δ _ _ _

include hdN hlN in
private theorem boundary_original : k.original.Valid N ↔ k.Equations N := by
  unfold Arms.Valid Boundary.Rows.Equations
  simp only [boundary_value k N hdN hlN]
  rfl

include hdN hlN in
private theorem boundary_valid (q : Boundary.Checked v.lists k.left k.inner) :
    (k.arms q).Valid N ↔ k.original.Valid N := by
  let M := N.reduct Hom.left
  let f := N.reduct Hom.right
  have sum : M.sum f = N := by funext w c; cases c <;> rfl
  have orig (δ) : k.original.value N δ [] = k.inner.pos.diagonal (k.inner.value (M.sum f) δ) := by
    rw [sum, boundary_value k N hdN hlN]
    apply congrArg k.right.diagonal
    funext ys
    cases ys <;> simp only [Boundary.Rows.inner, Arms.value, Boundary.Rows.value, Term.value,
      bindSelf_eval, supply_eval]
    rfl
  have body (δ) : (k.arms q).value N δ [] = q.fold.implementation M _ .fresh δ := by
    simp only [Boundary.Rows.arms, Arms.value, Term.value, Term.eval_map]
    exact congrFun (congrFun (congrFun (q.fold.body_eq _ _ M hdN hlN) _) .fresh) δ
  have eq := q.boundary_iff M hlN f
  simp only [← body, ← orig] at eq
  constructor
  · intro h δ xs
    cases xs with
    | nil => exact eq.mpr (fun ε => h ε []) δ
    | cons x xs => exact h δ (x :: xs)
  · intro h δ xs
    cases xs with
    | nil => exact eq.mp (fun ε => h ε []) δ
    | cons x xs => exact h δ (x :: xs)

end

theorem original_iff {v s src ps} {a t : Ty ps.length} (k : Template v s src ps a t)
    (N : Model (v.frag.sum (decl t)))
    (hd : N.reduct (v.data.comp Hom.left) = Data.model) (hl : N.reduct (v.lists.comp Hom.left) = Lists.model) :
    k.original.Valid N ↔ k.Equations N := by
  cases k with
  | whole pos e h u =>
    change (∀ δ xs, pos.At xs _ ((constant pos u).value N δ xs)) ↔ _
    simp only [constant_eval, Template.Equations]
    exact ⟨fun h δ => pos.at_ext (h δ), fun h δ xs => by rw [← h δ]; exact pos.at_refl _ _⟩
  | fallback pos first p z c =>
    unfold Arms.Valid Template.Equations
    apply forall_congr'; intro δ
    apply forall_congr'; intro xs
    cases xs <;> simp only [Template.original, Template.arms, Arms.value, Term.value,
      bindSelf_eval, supply_eval]
    rfl
  | pair d z w c shared =>
    change (∀ δ xs, N _ (.inr .fresh) δ xs = (paired _ _ z w c).value N δ xs xs) ↔ _
    exact ⟨fun h δ xs ys => (congrFun (h δ xs) ys).trans (pair_eval _ _ N hd hl z w c δ xs ys),
      fun h δ xs => funext fun ys => (h δ xs ys).trans (pair_eval _ _ N hd hl z w c δ xs ys).symm⟩
  | guarded r => exact r.valid_iff N hd
  | boundary k _ => exact boundary_original k N hd hl
  | qualified c => exact Qualified.valid_iff N c hd hl
  | matrix l r d nn nc cn cc _ =>
    change (∀ δ xs, l.At xs _ ((Ordered.matrix _ _ l r nn nc cn cc).value N δ xs)) ↔ _
    simp only [matrix_eval _ _ N hd hl, Template.Equations]
  | nested d z u c =>
    change (∀ δ xs, N _ (.inr .fresh) δ xs = (nested _ _ z u _).value N δ xs xs) ↔ _
    have h := fun δ xs => nested_eval _ _ N hd hl z u c.source (rename (insertTail _ _) c.source)
      δ xs (fun _ _ _ _ => rfl)
    exact ⟨fun ok δ xs => (ok δ xs).trans (h δ xs), fun ok δ xs => (ok δ xs).trans (h δ xs).symm⟩

theorem valid_iff {v s src ps} {a t : Ty ps.length} (k : Template v s src ps a t)
    (N : Model (v.frag.sum (decl t)))
    (hd : N.reduct (v.data.comp Hom.left) = Data.model) (hl : N.reduct (v.lists.comp Hom.left) = Lists.model)
    (law : k.Laws (N.reduct Hom.left)) : k.arms.Valid N ↔ k.Equations N := by
  have orig := original_iff k N hd hl
  cases k with
  | whole | fallback | pair | matrix | qualified | guarded => exact orig
  | boundary k q => exact (boundary_valid k N hd hl q).trans orig
  | nested d z u c =>
    have h := fun δ xs => nested_eval _ _ N hd hl z u c.source c.reduced δ xs (long_eval c _ law δ)
    exact ⟨fun ok δ xs => (ok δ xs).trans (h δ xs), fun ok δ xs => (ok δ xs).trans (h δ xs).symm⟩

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Proofs
