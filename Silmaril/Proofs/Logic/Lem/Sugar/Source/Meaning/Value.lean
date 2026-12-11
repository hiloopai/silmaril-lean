module

public import Silmaril.Proofs.Logic.Lem.Sugar.Source.Meaning.Range

public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Proofs
open Core Pattern Reconstruction.Expression

variable {ps : List String} {n : Nat} {qs : Fin n → Site ps} {l : Locals ps.length}
  {a b : Ty ps.length} {e : Surface.Expr} {es : List Surface.Expr}
  {T : TypeModel} {F : Fragment} {M : Model F} (δ : TyEnv ps.length) (cs : Terms F qs)

private theorem eval_bind (m : MonadInfo F) (a b : Ty ps.length) (ρ : Env δ l.ctx) :
    (m.op a b).eval M δ ρ = bindValue δ M m a b := by
  unfold MonadInfo.op bindValue
  exact eq_of_heq (((m.ref a b).eval_term (m.ref_type a b) M δ ρ).trans
    ((cast_heq _ _).trans (cast_heq _ _)).symm)

variable [O : @Observations T] {R : Config M ps.length}

theorem onMatch_hit (p : Pat M a) (ρ : Env δ l.ctx) (x : Val δ a)
    (next : Env δ (p.scope l).ctx → Val δ b) (miss : Val δ b)
    {σ : Env δ (p.scope l).ctx} (h : p.Matches δ x l ρ σ) :
    onMatch δ p ρ x next miss = next σ := by
  have ex : ∃ τ, p.Matches δ x l ρ τ := ⟨σ, h⟩
  rw [onMatch, dite_eq_left ex, p.matches_unique δ x ρ ex.choose_spec h]

private theorem onMatch_exists (p : Pat M a) (ρ : Env δ l.ctx) (x : Val δ a)
    (next : Env δ (p.scope l).ctx → Val δ b) (miss : Val δ b) (P : Val δ b → Prop) (no : ¬ P miss) :
    P (onMatch δ p ρ x next miss) ↔ ∃ σ, p.Matches δ x l ρ σ ∧ P (next σ) := by
  constructor
  · unfold onMatch
    split
    · rename_i h; exact fun k => ⟨_, h.choose_spec, k⟩
    · exact fun k => (no k).elim
  · rintro ⟨σ, h, k⟩; rw [onMatch_hit δ p ρ x next miss h]; exact k

private theorem onMatch_all (p : Pat M a) (ρ : Env δ l.ctx) (x : Val δ a)
    (next : Env δ (p.scope l).ctx → Bool) :
    onMatch (b := .bool) δ p ρ x next true = true ↔ ∀ σ, p.Matches δ x l ρ σ → next σ = true := by
  constructor
  · intro h σ k
    exact (onMatch_hit (b := .bool) δ p ρ x next true k).symm.trans h
  · intro h
    by_cases hit : ∃ σ, p.Matches δ x l ρ σ
    · exact (onMatch_hit (b := .bool) δ p ρ x next true hit.choose_spec).trans (h _ hit.choose_spec)
    · erw [onMatch, dite_eq_right hit]

variable {N : Model F} (H : LibraryAt R.library N)

include H

private theorem query_eq {seen : List String} {bs : List Binder} {q : Query b}
    (v : Binders qs R l seen bs q) (ok : Agree N M δ v.ops) :
    ((v.fill cs).lower R.library).eval N δ = v.value δ (evals δ cs N) := by
  classical
  induction v with
  | test x => exact eval_use δ cs x
  | list x g =>
    funext ρ
    simp only [Binders.fill, Binders.value, Expr.lower, branchIn H, literalIn H,
      List.map_cons, List.map_nil, eval_use]
    congr 1
  | set Q x g =>
    funext ρ
    simp only [Binders.fill, Binders.value, Expr.lower, branchIn H]
    erw [eval_use δ cs g]
    split <;> funext y <;> apply Bool.eq_iff_iff.mpr <;>
      erw [setIn H δ ρ Q _ ok, decide_eq_true_iff] <;> simp [*]
    erw [eval_use δ cs x]
    exact ⟨fun h => ⟨rfl, h.symm⟩, fun h => h.2.symm⟩
  | @quant l _ _ _ _ p u _ d _ xs ih =>
    obtain ⟨range, tail⟩ := parts ok
    obtain ⟨views, tail⟩ := parts tail
    funext ρ
    apply Bool.eq_iff_iff.mpr
    simp only [Binders.fill, Binders.value, Expr.lower, Term.eval, partialIn H δ _ _ _ _ views, ih tail]
    cases u <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff]
    · erw [someIn δ cs H d ρ range]
      simp only [exists_and_left]
      exact exists_congr fun x => and_congr_right fun _ =>
        onMatch_exists (b := .bool) δ p ρ x _ false (· = true) Bool.false_ne_true
    · erw [everyIn δ cs H d ρ range]
      constructor
      · intro h x σ hx hit
        exact (onMatch_all δ p ρ x _).mp (h x hx) σ hit
      · intro h x hx
        exact (onMatch_all δ p ρ x _).mpr (fun σ hit => h x σ hx hit)
  | collect x _ _ xs ih =>
    obtain ⟨views, tail⟩ := parts ok
    funext ρ
    simp only [Binders.fill, Binders.value, Expr.lower, concatMapIn H, partialIn H δ _ _ _ _ views,
      literalIn H, List.map_nil, eval_use, ih tail]
    rfl
  | @image l _ _ _ _ p b _ _ d _ xs ih =>
    obtain ⟨range, tail⟩ := parts ok
    obtain ⟨views, tail⟩ := parts tail
    funext ρ y
    apply Bool.eq_iff_iff.mpr
    let k := R.library.matching p ((xs.fill cs).lower R.library) (some (.lam (.bool false)))
    change ((d.domain cs).someWhere R.library).eval N δ ρ (fun x => k.eval N δ ρ x y) = true ↔ _
    erw [someIn δ cs H d ρ range]
    simp only [k, partialIn H δ _ _ _ _ views, ih tail, Term.eval, Binders.value, decide_eq_true_iff, exists_and_left]
    exact exists_congr fun x => and_congr_right fun _ =>
      onMatch_exists (b := setTy b) δ p ρ x _ (fun _ => false) (fun s => s y = true) Bool.false_ne_true

private theorem actions_eq {bs : List (Surface.Pattern × Surface.Expr)} {m : MonadInfo F}
    (v : Actions qs R m b e l bs) (ok : Agree N M δ v.ops) :
    ((v.fill cs).lower R.library).eval N δ = v.valueIn δ N (evals δ cs N) := by
  induction v with
  | done x => exact eval_use δ cs x
  | @bind l _ _ _ a p x _ h xs ih =>
    funext ρ
    simp only [Actions.fill, Actions.valueIn, Expr.lower, Term.eval, eval_use]
    erw [eval_bind]
    apply congrArg
    funext y
    exact (totalIn δ p _ ρ y (p.matches_of_irrefutable δ y ρ h).choose_spec ok).trans
      (congrFun (ih (rest ok)) _)
  | bindCase c x _ _ xs ih =>
    obtain ⟨views, tail⟩ := parts ok
    funext ρ
    simp only [Actions.fill, Actions.valueIn, Expr.lower, Term.eval, eval_use,
      partialIn H δ _ _ _ _ views, ih tail]
    erw [eval_bind]
    rfl

private theorem form_eq {src : Surface.ExprNode} (v : Form qs R l src a) (ok : Agree N M δ v.ops) :
    ((v.fill cs).lower R.library).eval N δ = v.valueIn δ N (evals δ cs N) := by
  cases v with
  | list us => funext ρ; exact (literalIn H δ ρ _).trans (eval_items δ cs us ρ)
  | empty => funext ρ; exact eval_pack δ _ _ _ ρ ok
  | set Q us =>
    funext ρ
    simp only [Form.fill, Form.valueIn, eval_pack δ _ _ _ ρ (rest ok), Expr.lower]
    congr 1
    funext y
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff, ← eval_items]
    exact setIn H δ ρ Q _ ok y
  | quant _ xs | collect _ xs => exact query_eq δ cs H xs ok
  | image xs =>
    obtain ⟨box, rest⟩ := parts ok
    funext ρ
    exact (eval_pack δ _ _ _ ρ box).trans (congrArg _ (congrFun (query_eq δ cs H xs rest) ρ))
  | action _ xs => exact actions_eq δ cs H xs ok

theorem realizesIn : Realizes N δ (code R) (agrees R N δ) (valueIn R N δ) := by
  intro q n qs op cs ok
  exact (moveContext δ (Adapter.locals_context q.locals q.ctx) _).trans
    (congrArg _ (form_eq δ cs H op ok))

omit H in
theorem realizes (R : Config M ps.length) (ok : Condition (forms R) F) :
    Realizes M δ (code R) ok (value R δ) :=
  fun op cs _ => realizesIn δ ⟨R.library.data.agrees, R.library.lists.agrees⟩ op cs (fun _ _ => rfl)

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Proofs
