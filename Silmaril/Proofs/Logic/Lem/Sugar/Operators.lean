module

public import Silmaril.Logic.Lem.Sugar.Operators.Defs
public import Silmaril.Logic.Lem.Pattern.Thms

public section
namespace Silmaril.Logic.Lem.Sugar.Proofs
open Core Pattern

variable {T : TypeModel} {F : Fragment} {M : Model F} {n d : Nat} {Γ : Ctx n d}
  {a b : Ty n} {l : Locals n} (L : Library M) (δ : TyEnv n) (ρ : Env δ Γ)

theorem eval_branch (p : Term F Γ .bool) (yes no : Term F Γ b) :
    (branch L.data p yes no).eval M δ ρ =
      if (show Bool from p.eval M δ ρ) then yes.eval M δ ρ else no.eval M δ ρ := by
  simp only [branch, Term.eval, Includes.eval]
  rfl

theorem eval_neg (p : Term F Γ .bool) :
    (L.neg p).eval M δ ρ = true ↔ ¬ p.eval M δ ρ = true := by
  rw [Library.neg, eval_branch]
  have aux (x : Bool) : (if x then false else true) = true ↔ ¬ x = true := by cases x <;> decide
  exact aux _

theorem eval_binary (op : Connective) (p q : Bool) :
    (L.binary op).eval M δ ρ p q = true ↔ op.holds (p = true) (q = true) := by
  cases op <;> simp only [Library.binary, Library.neg, branch, Term.eval, Term.eval_map, L.data.agrees, Connective.holds]
  all_goals cases p <;> cases q <;> first | (change true = true ↔ _; decide) | (change false = true ↔ _; decide)

theorem eval_literal (ts : List (Term F Γ a)) :
    (L.literal a ts).eval M δ ρ = ts.map (fun t => t.eval M δ ρ) := by
  induction ts <;>
    simp only [Library.literal, Term.eval, Includes.eval, Lists.eval_nil, Lists.eval_cons,
      List.map, *] <;> rfl

private theorem fold_cons {α : Type} (xs ys : List α) :
    xs.foldr List.cons ys = xs ++ ys := by
  induction xs <;> simp [*]

private theorem fold_flatMap {α β : Type} (xs : List α) (k : α → List β) :
    xs.foldr (fun x ys => (k x).foldr List.cons ys) [] = xs.flatMap k := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih, fold_cons, List.flatMap_cons]

private theorem eval_fold (a b : Ty n) :
    Term.eval (a := .arr (.arr a (.arr b b)) (.arr b (.arr (.list a) b))) M δ
      ((Lists.foldr a b).map L.lists.hom) ρ = List.foldr := by
  exact (L.lists.eval δ (Lists.foldr a b) ρ).trans rfl

theorem eval_concatMap (xs : Term F Γ (.list a)) (k : Term F Γ (.arr a (.list b))) :
    (L.concatMap xs k).eval M δ ρ = List.flatMap (k.eval M δ ρ) (xs.eval M δ ρ) := by
  simp only [Library.concatMap, Term.letIn, Term.eval, eval_fold, Includes.eval, Lists.eval_cons,
    eval_literal, List.map_nil]
  exact fold_flatMap (xs.eval M δ ρ) (k.eval M δ ρ)

theorem eval_all (Q : Full M) (p : Val δ a → Bool) :
    (Q.all a).eval M δ ρ p = true ↔ ∀ x, p x = true := by
  let u : Term ⟨Indreln.Compile.Quantifier⟩ Γ (.arr (setTy a) .bool) :=
    .global ⟨_, Indreln.Compile.Quantifier.all, fun _ => a⟩
  change (u.map Q.hom).eval M δ ρ p = true ↔ _
  rw [Includes.eval]
  classical
  exact decide_eq_true_iff

private theorem eval_leibniz (Q : Full M) (t : Term F Γ a) (x : Val δ a) :
    (L.leibniz Q t).eval M δ ρ x = true ↔ t.eval M δ ρ = x := by
  let z := t.eval M δ ρ
  let γ := (ρ.push z).push x
  refine (eval_all δ γ Q (a := setTy a)
    (fun f => (L.binary .imp).eval M δ (γ.push f) (f z) (f x))).trans ?_
  refine (forall_congr' fun f => eval_binary L δ (γ.push (a := setTy a) f) .imp (f z) (f x)).trans ?_
  change (∀ f : Val δ a → Bool, f z = true → f x = true) ↔ _
  classical
  exact ⟨fun h => of_decide_eq_true (h (fun z => decide (t.eval M δ ρ = z)) (by simp [z])),
    fun e f hp => e ▸ hp⟩

private theorem fold_equal {α : Type} (point : α) (eq : α → α → Bool)
    (h : ∀ x y, eq x y = true ↔ x = y) (xs ys : List α) :
    xs.foldr (fun x k zs => if zs.isEmpty then false else
      let p := Primitives.splitList point zs
      if eq x p.1 then k p.2 else false) List.isEmpty ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      rw [List.foldr_cons]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, show Primitives.splitList point (y :: ys) = (y, ys) from rfl]
      by_cases hit : eq x y = true
      · simpa only [hit, ↓reduceIte, List.cons.injEq, ← h, true_and] using ih ys
      · simp only [hit, ↓reduceIte, Bool.false_eq_true, List.cons.injEq, ← h, false_and]

private theorem eval_listEqual (P : Includes M Primitives.model)
    (eq : Term F Γ (.arr a (setTy a))) (xs : Term F Γ (.list a))
    (h : ∀ x y, eq.eval M δ ρ x y = true ↔ x = y) (ys : List (Val δ a)) :
    (L.listEqual P eq xs).eval M δ ρ ys = true ↔ xs.eval M δ ρ = ys := by
  simp only [Library.listEqual, Term.letIn, branch, Term.eval, eval_fold, Includes.eval]
  exact fold_equal (a.denote δ).point (eq.eval M δ ρ) h (xs.eval M δ ρ) ys

theorem eval_singleton (Q : EqualityAt M a) (t : Term F Γ a) (x : Val δ a) :
    (L.singleton Q t).eval M δ ρ x = true ↔ t.eval M δ ρ = x := by
  induction Q generalizing d with
  | test op law => exact law δ ρ t x
  | list P elem ih =>
    exact eval_listEqual L δ ρ P (.lam (L.singleton elem (.var 0))) t
      (fun y z => ih (ρ.push y) (.var 0) z) x
  | full Q => exact eval_leibniz L δ ρ Q t x
  | bool =>
    have eq (p q : Bool) : (p = true ↔ q = true) ↔ p = q := by cases p <;> cases q <;> decide
    exact (eval_binary L δ ρ .equiv _ _).trans (eq _ _)
  | prod left right hl hr =>
    simp only [Library.singleton, Term.letIn, Term.eval, Includes.eval, Data.eval_fst, Data.eval_snd]
    erw [eval_binary, Connective.holds, hl, hr]
    simp only [Term.eval, Includes.eval, Data.eval_fst, Data.eval_snd]
    exact Prod.ext_iff.symm

private theorem eval_all_at (Q : LogicAt M a) (p : Val δ a → Bool) :
    (Q.all L).eval M δ ρ p = true ↔ ∀ x, p x = true := by
  induction Q generalizing d with
  | full Q => exact eval_all δ ρ Q p
  | bool =>
    refine (eval_binary L δ (ρ.push (a := setTy .bool) p) .conj (p false) (p true)).trans ?_
    exact ⟨fun h x => Bool.casesOn x h.1 h.2, fun h => ⟨h false, h true⟩⟩
  | prod left right hl hr =>
    simp only [LogicAt.all, Term.eval, Includes.eval, Data.eval_pair]
    erw [hl]
    refine (forall_congr' fun x => hr _ _).trans ?_
    exact ⟨fun h x => h x.1 x.2, fun h x y => h (x, y)⟩

private theorem fold_every {α : Type} (xs : List α) (f : α → Bool) :
    xs.foldr (fun x y => if f x then y else false) true = true ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.foldr_cons, List.forall_mem_cons, ← ih]; cases f x <;> simp

private theorem eval_everyList (xs : Term F Γ (.list a)) (p : Val δ a → Bool) :
    (L.everyList xs).eval M δ ρ p = true ↔ ∀ x ∈ (show List (Val δ a) from xs.eval M δ ρ), p x = true := by
  simp only [Library.everyList, Term.letIn, branch, Term.eval, eval_fold, Term.eval_map, L.data.agrees]
  exact fold_every (xs.eval M δ ρ) p

theorem eval_every (dom : Domain M Γ a) (p : Val δ a → Bool) :
    (dom.every L).eval M δ ρ p = true ↔ ∀ x, dom.mem δ ρ x → p x = true := by
  cases dom with
  | unbounded Q => simpa [Domain.every, Domain.mem] using eval_all_at L δ ρ Q p
  | set Q s =>
    let γ := (ρ.push (s.eval M δ ρ)).push (a := setTy a) p
    refine (eval_all_at L δ γ Q
      (fun x => (L.binary .imp).eval M δ (γ.push x) (s.eval M δ ρ x) (p x))).trans ?_
    exact forall_congr' fun x => eval_binary L δ (γ.push x) .imp _ _
  | list xs => exact eval_everyList L δ ρ xs p
  | finite ts =>
    simp only [Domain.every, Domain.mem, eval_everyList, eval_literal, List.mem_map]

theorem eval_someWhere (dom : Domain M Γ a) (p : Val δ a → Bool) :
    (dom.someWhere L).eval M δ ρ p = true ↔ ∃ x, dom.mem δ ρ x ∧ p x = true := by
  simp only [Domain.someWhere, Term.letIn, Term.eval, eval_neg]
  change (¬ (dom.every L).eval M δ ρ (fun x => _) = true) ↔ _
  erw [eval_every]
  simp only [Classical.not_forall, exists_prop]
  apply exists_congr; intro x
  erw [eval_neg, not_not]
  rfl

theorem eval_union (dom : Domain M Γ a) (k : Term F Γ (.arr a (setTy b))) (y : Val δ b) :
    (dom.union L k).eval M δ ρ y = true ↔ ∃ x, dom.mem δ ρ x ∧ k.eval M δ ρ x y = true := by
  exact eval_someWhere L δ ρ dom (fun x => k.eval M δ ρ x y)

theorem eval_setLiteral (Q : EqualityAt M a) (ts : List (Term F Γ a)) (y : Val δ a) :
    (L.setLiteral Q ts).eval M δ ρ y = true ↔ ∃ t ∈ ts, t.eval M δ ρ = y := by
  simp only [Library.setLiteral, eval_union, Domain.mem, eval_literal, Term.eval]
  refine (exists_congr fun x => and_congr_right fun _ =>
    eval_singleton L δ (ρ.push x) Q (.var 0) y).trans ?_
  change (∃ x ∈ ts.map (fun t => t.eval M δ ρ), x = y) ↔ _
  simp

variable [O : @Observations T]

/-- The curried closure crosses contexts when used under the auxiliary lambdas. -/
theorem apply_closure {N : Model F} (p : Pat M a) (u : Term F Γ a) (f : Term F Γ (p.arrows b))
    (t : Term F (p.scope l).ctx b) (γ : Env δ l.ctx) (σ : Env δ (p.scope l).ctx)
    (hm : p.Matches δ (u.eval M δ ρ) l γ σ)
    (hf : f.eval M δ ρ = (p.close l t).eval N δ γ) :
    (p.feed u f).eval M δ ρ = t.eval N δ σ := by
  induction p generalizing l b with
  | wild => subst σ; exact hf
  | bind => subst σ; exact congrFun hf (u.eval M δ ρ)
  | via v p ih =>
    obtain ⟨y, h, hm⟩ := hm
    rw [← ((v.law δ ρ u y).mp h).2] at hm
    exact ih _ f t γ σ hm hf
  | both p q ip iq =>
    obtain ⟨τ, hp, hq⟩ := hm
    exact iq u _ t τ σ hq (ip u f (q.close _ t) γ τ hp hf)

theorem matching_hit (p : Pat M a) (t : Term F (p.scope l).ctx b)
    (miss : Option (Term F l.ctx b)) (γ : Env δ l.ctx) (x : Val δ a)
    (σ : Env δ (p.scope l).ctx) (h : p.Matches δ x l γ σ) :
    (L.matching p t miss).eval M δ γ x = t.eval M δ σ := by
  let v := (p.close l t).eval M δ γ
  cases miss with
  | none => exact apply_closure δ ((γ.push v).push x) p (.var 0) (.var 1) t γ σ h rfl
  | some no =>
    let η := ((γ.push (no.eval M δ γ)).push v).push x
    have hit := (p.test_iff L.data δ (Term.var (Γ := ((l.ctx.push b).push (p.arrows b)).push a) 0) η γ).mpr ⟨σ, h⟩
    change (branch L.data (p.test L.data (.var 0)) (p.feed (.var 0) (.var 1)) (.var 2)).eval M δ η = _
    erw [eval_branch, ite_eq_left hit]
    exact apply_closure δ η p (.var 0) (.var 1) t γ σ h rfl

theorem matching_miss (p : Pat M a) (t : Term F (p.scope l).ctx b)
    (no : Term F l.ctx b) (γ : Env δ l.ctx) (x : Val δ a)
    (h : ¬ ∃ σ, p.Matches δ x l γ σ) :
    (L.matching p t (some no)).eval M δ γ x = no.eval M δ γ := by
  let η := ((γ.push (no.eval M δ γ)).push ((p.close l t).eval M δ γ)).push x
  have miss := mt (p.test_iff L.data δ (Term.var (Γ := ((l.ctx.push b).push (p.arrows b)).push a) 0) η γ).mp h
  change (branch L.data (p.test L.data (.var 0)) (p.feed (.var 0) (.var 1)) (.var 2)).eval M δ η = _
  erw [eval_branch, ite_eq_right miss]
  rfl

end Silmaril.Logic.Lem.Sugar.Proofs
