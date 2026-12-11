module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Code
public import Silmaril.Proofs.Logic.Lem.Sugar.Source.Meaning.Operations

public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Proofs
open Core Pattern Reconstruction.Expression

variable {ps : List String} {n : Nat} {qs : Fin n → Site ps} {l : Locals ps.length}
  {a b : Ty ps.length} {e : Surface.Expr} {es : List Surface.Expr}
  {T : TypeModel} {F : Fragment} {M : Model F} (δ : TyEnv ps.length) (cs : Terms F qs)

abbrev evals (M : Model F) : Values (T := T) δ qs := fun i => (cs i).eval M δ

theorem moveContext {c d : Adapter.Context ps.length} (h : c = d) (t : Term F c.2 a) :
    (cast (congrArg (fun x : Adapter.Context _ => Term F x.2 a) h) t).eval M δ =
      cast (congrArg (fun x : Adapter.Context _ => Env δ x.2 → Val δ a) h) (t.eval M δ) := by
  cases h; rfl

private theorem moveSite {q q' : Site ps} (h : q = q') (t : q.Code F) :
    (cast (congrArg (Site.Code F) h) t).eval M δ = cast (congrArg (Site.Value δ) h) (t.eval M δ) := by
  cases h; rfl

theorem eval_use (x : Use qs l e a) :
    (x.term cs).eval M δ = x.value δ (evals δ cs M) := by
  unfold Use.term Use.value
  exact (moveContext δ (Pattern.Linker.scope l).property.types.symm _).trans (congrArg _ (moveSite δ x.same _))

theorem eval_items (us : Items qs l a es) (ρ : Env δ l.ctx) :
    (us.terms cs).map (fun t => t.eval M δ ρ) = us.values δ (evals δ cs M) ρ := by
  induction us <;> simp only [Items.terms, Items.values, List.map_nil, List.map_cons, eval_use, *]

variable {N : Model F}

private theorem eval_unpack (k : Sets.Representation M) (t : Term F l.ctx (k.type a)) (ρ : Env δ l.ctx)
    (ok : Agree N M δ (readOps l.ctx a k)) :
    (k.unpack t).eval N δ ρ = members δ k (t.eval N δ ρ) := by
  cases k with
  | predicate => rfl
  | nominal k =>
    change k.read.eval N δ ρ (t.eval N δ ρ) = _
    rw [firstOp ok]
    exact k.read_eq δ ρ _

private theorem allIn {d} {Γ : Ctx ps.length d} {L : Library M} {ts} (Q : LogicAt M a)
    (ρ : Env δ Γ) (ok : Agree N M δ (operation (Q.all L (Γ := Γ)) :: ts)) (f : Val δ a → Bool) :
    (Q.all L).eval N δ ρ f = true ↔ ∀ x, f x = true := by
  rw [firstOp ok]
  simpa only [Domain.every, Domain.mem, true_implies] using eval_every L δ ρ (.unbounded Q) f

variable [O : @Observations T] {R : Config M ps.length}

theorem eval_pack (L : Library M) (k : Sets.Representation M) (x : Expr M l (setTy a))
    (ρ : Env δ l.ctx) (ok : Agree N M δ (writeOps l.ctx a k)) :
    ((k.pack x).lower L).eval N δ ρ = pack δ k ((x.lower L).eval N δ ρ) := by
  cases k with
  | predicate => rfl
  | nominal k =>
    change k.write.eval N δ ρ ((x.lower L).eval N δ ρ) = _
    rw [firstOp ok]
    exact k.write_eq δ ρ _

variable (H : LibraryAt R.library N) {s : Binder} {p : Pat M a}
    (v : Restriction qs R l s p) (ρ : Env δ l.ctx) (ok : Agree N M δ v.ops)

include H ok

theorem everyIn (f : Val δ a → Bool) :
    ((v.domain cs).every R.library).eval N δ ρ f = true ↔
      ∀ x, v.mem δ (evals δ cs N) ρ x → f x = true := by
  cases v with
  | name Q =>
    simp only [Restriction.domain, Restriction.mem, Domain.every, true_implies]
    exact allIn δ Q ρ ok f
  | list u _ =>
    change ((Domain.list (u.term cs)).every (library H)).eval N δ ρ f = true ↔ _
    simp only [eval_every, Domain.mem, Restriction.mem, eval_use]
  | finite _ us _ =>
    let xs := R.library.literal a (us.terms cs)
    change ((Domain.list xs).every (library H)).eval N δ ρ f = true ↔ _
    simp only [eval_every, Domain.mem, xs, literalIn H, eval_items, Restriction.mem]
  | set Q u _ =>
    let xs := (R.sets.unpack (u.term cs)).eval N δ ρ
    let γ := (ρ.push xs).push (a := setTy a) f
    refine (allIn δ Q γ ok (fun x => ((library H).binary .imp).eval N δ (γ.push x) (xs x) (f x))).trans ?_
    refine forall_congr' fun x => (eval_binary (library H) δ (γ.push x) .imp _ _).trans ?_
    simp only [Connective.holds, Restriction.mem, xs, eval_unpack δ _ _ ρ (rest ok), eval_use]
    rfl

theorem someIn (f : Val δ a → Bool) :
    ((v.domain cs).someWhere R.library).eval N δ ρ f = true ↔
      ∃ x, v.mem δ (evals δ cs N) ρ x ∧ f x = true := by
  have neg {d} {Γ : Ctx ps.length d} (γ : Env δ Γ) (u : Term F Γ .bool) :
      (R.library.neg u).eval N δ γ = true ↔ ¬ u.eval N δ γ = true :=
    eval_neg (library H) δ γ u
  simp only [Domain.someWhere, Term.letIn, Term.eval, neg]
  change (¬ ((v.domain cs).every R.library).eval N δ ρ (fun x => _) = true) ↔ _
  erw [everyIn δ cs H v ρ ok]
  simp only [Classical.not_forall, exists_prop]
  apply exists_congr; intro x
  erw [neg, not_not]
  rfl

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Proofs
