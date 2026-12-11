module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Code
public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Value

public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Proofs
open Core Pattern Reconstruction.Expression

variable {ps : List String} {n : Nat} {qs : Fin n → Site ps} {l : Locals ps.length}
  {a b : Ty ps.length} {e : Surface.Expr} {es : List Surface.Expr}
  {T : TypeModel} {F : Fragment} {M : Model F} (δ : TyEnv ps.length) (cs : Terms F qs)

private abbrev evals (M : Model F) : Values (T := T) δ qs := fun i => (cs i).eval M δ

private theorem moveContext {c d : Adapter.Context ps.length} (h : c = d) (t : Term F c.2 a) :
    (cast (congrArg (fun x : Adapter.Context _ => Term F x.2 a) h) t).eval M δ =
      cast (congrArg (fun x : Adapter.Context _ => Env δ x.2 → Val δ a) h) (t.eval M δ) := by
  cases h; rfl

private theorem moveSite {q q' : Site ps} (h : q = q') (t : q.Code F) :
    (cast (congrArg (Site.Code F) h) t).eval M δ = cast (congrArg (Site.Value δ) h) (t.eval M δ) := by
  cases h; rfl

private theorem eval_use (x : Use qs l e a) :
    (x.term cs).eval M δ = x.value δ (evals δ cs M) := by
  unfold Use.term Use.value
  exact (moveContext δ (Pattern.Linker.scope l).property.types.symm _).trans (congrArg _ (moveSite δ x.same _))

private theorem eval_items (us : Items qs l a es) (ρ : Env δ l.ctx) :
    (us.terms cs).map (fun t => t.eval M δ ρ) = us.values δ (evals δ cs M) ρ := by
  induction us <;> simp only [Items.terms, Items.values, List.map_nil, List.map_cons, eval_use, *]

private theorem eval_unpack (k : Sets.Representation M) (t : Term F l.ctx (k.type a)) (ρ : Env δ l.ctx) :
    (k.unpack t).eval M δ ρ = members δ k (t.eval M δ ρ) := by
  cases k with
  | predicate => rfl
  | nominal k => exact k.read_eq δ ρ _

private theorem eval_bind (m : MonadInfo F) (a b : Ty ps.length) (ρ : Env δ l.ctx) :
    (m.op a b).eval M δ ρ = bindValue δ M m a b := by
  unfold MonadInfo.op bindValue
  exact eq_of_heq (((m.ref a b).eval_term (m.ref_type a b) M δ ρ).trans
    ((cast_heq _ _).trans (cast_heq _ _)).symm)

variable [O : @Observations T] {R : Config M ps.length}

private theorem eval_pack (L : Library M) (k : Sets.Representation M) (x : Expr M l (setTy a))
    (ρ : Env δ l.ctx) :
    ((k.pack x).lower L).eval M δ ρ = pack δ k ((x.lower L).eval M δ ρ) := by
  cases k with
  | predicate => rfl
  | nominal k => exact k.write_eq δ ρ _

private theorem eval_range {s : Binder} {p : Pat M a} (d : Restriction qs R l s p)
    (ρ : Env δ l.ctx) (x : Val δ a) :
    (d.domain cs).mem δ ρ x ↔ d.mem δ (evals δ cs M) ρ x := by
  cases d <;> simp only [Restriction.domain, Domain.mem, Restriction.mem, eval_use, eval_unpack,
    ← eval_items, List.mem_map]

theorem onMatch_hit (p : Pat M a) (ρ : Env δ l.ctx) (x : Val δ a)
    (next : Env δ (p.scope l).ctx → Val δ b) (miss : Val δ b)
    {σ : Env δ (p.scope l).ctx} (h : p.Matches δ x l ρ σ) :
    onMatch δ p ρ x next miss = next σ := by
  have ex : ∃ τ, p.Matches δ x l ρ τ := ⟨σ, h⟩
  rw [onMatch, dite_eq_left ex, p.matches_unique δ x ρ ex.choose_spec h]

private theorem partialMatch (L : Library M) (p : Pat M a) (t : Term F (p.scope l).ctx b)
    (miss : Term F l.ctx b) (ρ : Env δ l.ctx) :
    (L.matching p t (some miss)).eval M δ ρ =
      fun x => onMatch δ p ρ x (t.eval M δ) (miss.eval M δ ρ) := by
  funext x
  unfold onMatch
  split
  · exact matching_hit L δ p t _ ρ x _ ‹∃ _, _›.choose_spec
  · exact matching_miss L δ p t miss ρ x ‹_›

private theorem query_eq {seen : List String} {bs : List Binder} {q : Query b}
    (v : Binders qs R l seen bs q) :
    ((v.fill cs).lower R.library).eval M δ = v.value δ (evals δ cs M) := by
  classical
  induction v with
  | test x => exact eval_use δ cs x
  | list x g =>
    funext ρ
    simp only [Binders.fill, Binders.value, Expr.lower, eval_branch, eval_literal,
      List.map_cons, List.map_nil, eval_use]
    congr 1
  | set Q x g =>
    funext ρ
    simp only [Binders.fill, Binders.value, Expr.lower, eval_branch]
    erw [eval_use δ cs g]
    split <;> funext y <;> apply Bool.eq_iff_iff.mpr <;>
      erw [eval_setLiteral, decide_eq_true_iff] <;> simp [*]
    erw [eval_use δ cs x]
    exact ⟨fun h => ⟨rfl, h⟩, And.right⟩
  | @quant l _ _ _ _ p u _ d _ xs ih =>
    funext ρ
    apply (Expr.lower_iff R.library δ _ ρ _).mpr
    have test (σ : Env δ (p.scope l).ctx) : (xs.fill cs).Denotes δ σ true ↔ xs.value δ (evals δ cs M) σ = true :=
      (Expr.lower_iff R.library δ (xs.fill cs) σ true).symm.trans (congrArg (· = true) (congrFun ih σ)).to_iff
    simp only [Binders.fill, Binders.value, Expr.Denotes, eval_range, test]
    cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact decide_eq_true_iff
  | collect x _ _ xs ih =>
    funext ρ
    simp only [Binders.fill, Binders.value, Expr.lower, eval_concatMap, partialMatch,
      eval_literal, List.map_nil, eval_use, ih]
    rfl
  | image d _ xs ih =>
    funext ρ
    apply (Expr.lower_iff R.library δ _ ρ _).mpr
    simp only [Binders.fill, Binders.value, Expr.Denotes,
      eval_range, ← Expr.lower_iff R.library δ (xs.fill cs), ih]
    intro y
    erw [decide_eq_true_iff]
    constructor
    · rintro ⟨x, σ, hd, hm, hy⟩
      exact ⟨x, σ, _, hd, hm, rfl, hy⟩
    · rintro ⟨x, σ, _, hd, hm, rfl, hy⟩
      exact ⟨x, σ, hd, hm, hy⟩

private theorem actions_eq {bs : List (Surface.Pattern × Surface.Expr)} {m : MonadInfo F}
    (v : Actions qs R m b e l bs) :
    ((v.fill cs).lower R.library).eval M δ = v.value δ (evals δ cs M) := by
  induction v with
  | done x => exact eval_use δ cs x
  | @bind l _ _ _ a p x _ h xs ih =>
    funext ρ
    simp only [Actions.fill, Actions.value, Expr.lower, Term.eval, eval_use]
    erw [eval_bind]
    apply congrArg
    funext y
    exact (matching_hit R.library δ p _ none ρ y _ (p.matches_of_irrefutable δ y ρ h).choose_spec).trans
      (congrFun ih _)
  | bindCase c x _ _ xs ih =>
    funext ρ
    simp only [Actions.fill, Actions.value, Expr.lower, Term.eval, eval_use, partialMatch, ih]
    erw [eval_bind]
    rfl

private theorem form_eq {src : Surface.ExprNode} (v : Form qs R l src a) :
    ((v.fill cs).lower R.library).eval M δ = v.value δ (evals δ cs M) := by
  funext ρ
  cases v <;> simp only [Form.fill, Form.value, eval_pack, query_eq, actions_eq, Expr.lower,
    eval_literal, eval_items]
  case list => rfl
  case empty => rfl
  case set Q us =>
    congr 1
    funext y
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff, ← eval_items, List.mem_map]
    exact eval_setLiteral R.library δ ρ Q _ y

theorem realizes (R : Config M ps.length) (ok : Condition (forms R) F) :
    Realizes M δ (code R) ok (value R δ) := by
  intro q n qs op cs _
  exact (moveContext δ (Adapter.locals_context q.locals q.ctx) _).trans
    (congrArg _ (form_eq δ cs op))

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Proofs
