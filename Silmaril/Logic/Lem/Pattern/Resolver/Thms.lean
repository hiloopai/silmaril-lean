module

public import Silmaril.Logic.Lem.Pattern.Resolver.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Resolver

/-! # Correspondence between checked clauses and parsed arms -/

public section

namespace Silmaril.Logic.Lem.Pattern.Resolver

open Core

/-- Visible tuple groups have exactly the same arity, with no truncated component checks. -/
theorem agreesOnTuples_tuple_iff {s t : Surface.Span} {ps ts} :
    agreesOnTuples ⟨s, .tuple ps⟩ ⟨t, .tuple ts⟩ = true ↔
      ps.length = ts.length ∧ ∀ pair ∈ ps.zip ts, agreesOnTuples pair.1 pair.2 = true :=
  Proofs.agreesOnTuples_tuple_iff

variable [TypeModel] [Observations] {F : Fragment} {M : Model F} {n : Nat} {R : Resolver M n}
  {l : Locals n} {a r : Ty n} {body : Body F r}
  {rows : List (Surface.Pattern × Surface.Expr)} {cs : List (Clause M l a r)}

/-- At any expected type, a flat tuple resolves exactly as a right fold of
binary tuples. Sharing the original span also preserves diagnostics. -/
theorem resolve_tuple (R : Resolver M n) (l : Locals n) (s : Surface.Span)
    (p last : Surface.Pattern) (ps : List Surface.Pattern) (a : Ty n) :
    R.resolve l ⟨s, .tuple ((p :: ps) ++ [last])⟩ a =
      R.resolve l ((p :: ps).foldr (fun x y => ⟨s, .tuple [x, y]⟩) last) a :=
  Proofs.resolve_tuple R l s p last ps a

/-- An annotation requires visible agreement on tuple arities and the
expected Core type. It leaves the resolved pattern and scope unchanged. -/
theorem resolve_typed_iff (R : Resolver M n) (l : Locals n) (s : Surface.Span)
    (p : Surface.Pattern) (ty : Surface.Ty) (v : {t : Pat M a // t.Linear}) :
    R.resolve l ⟨s, .typed p ty⟩ a = .ok v ↔
      Resolver.agreesOnTuples p ty = true ∧ R.annotationAt? ty a = some a ∧ R.resolve l p a = .ok v :=
  Proofs.resolve_typed_iff R l s p ty v

/-- Both components resolve in the original scope. The combined pattern
must be linear, and its bindings are threaded by `Pat.matches_pair`. -/
theorem resolve_pair_iff (R : Resolver M n) (l : Locals n) (s : Surface.Span)
    {b : Ty n} (p q : Surface.Pattern) (v : {t : Pat M (.prod a b) // t.Linear}) :
    R.resolve l ⟨s, .tuple [p, q]⟩ (.prod a b) = .ok v ↔
      ∃ x y, R.resolve l p a = .ok x ∧ R.resolve l q b = .ok y ∧
        v.val = Pat.pair R.data x.val y.val :=
  Proofs.resolve_pair_iff R l s p q v

/-- A linear record pattern resolves exactly when all the written
projections compose in order and no canonical label is repeated. -/
theorem resolve_record_iff (R : Resolver M n) (l : Locals n) (s : Surface.Span)
    (fs : List (Surface.Path × Surface.Pattern)) (v : {t : Pat M a // t.Linear}) :
    R.resolve l ⟨s, .record fs⟩ a = .ok v ↔
      ∃ ks, R.RecordFields l a fs ks v.val ∧ ks.Nodup :=
  Proofs.resolve_record_iff R l s fs v

/-- No field is skipped, even if the child binds nothing. -/
theorem RecordFields.labels {fs ks v} (fields : R.RecordFields l a fs ks v) :
    fs.map (fun f => (R.member? f.1 a).map Member.key) = ks.map some := by
  induction fields with
  | nil => rfl
  | cons hf _ _ ih => simp only [List.map_cons, hf, Option.map_some, ih]

/-- Missing fields, repeated aliases and repeated binder names all
exclude success. Output slots use the usual nearest-first order. -/
theorem resolve_record_labels {s fs v} (ok : R.resolve l ⟨s, .record fs⟩ a = .ok v) :
    ∃ ks : List (List String), fs.map (fun f => (R.member? f.1 a).map Member.key) = ks.map some ∧
      ks.Nodup ∧ ((v.val.scope []).map Prod.fst).Nodup := by
  obtain ⟨ks, fields, uniq⟩ := (resolve_record_iff R l s fs v).mp ok
  exact ⟨ks, fields.labels, uniq, v.property⟩

/-- Resolution keeps the order and checks each body in exactly its own pattern scope. -/
theorem armsWith_spec {body : Surface.Pattern → Body F r}
    (h : R.armsWith l a r body rows = .ok cs) :
    rows.length = cs.length ∧ ∀ (i : Nat) c, cs[i]? = some c →
      ∃ src rhs, rows[i]? = some (src, rhs) ∧ R.resolve l src a = .ok ⟨c.pat, c.linear⟩ ∧
        body src (c.pat.scope l) rhs = .ok c.body :=
  Proofs.armsWith_spec h

/-- Resolution keeps the order and checks each body in exactly its own pattern scope. -/
theorem arms_spec (h : R.arms l a r body rows = .ok cs) :
    rows.length = cs.length ∧ ∀ (i : Nat) c, cs[i]? = some c →
      ∃ src rhs, rows[i]? = some (src, rhs) ∧ R.resolve l src a = .ok ⟨c.pat, c.linear⟩ ∧
        body (c.pat.scope l) rhs = .ok c.body :=
  armsWith_spec (body := fun _ => body) h

/-- A partial result identifies the original row, its bindings, and failure of every earlier row. -/
theorem winner (h : R.arms l a r body rows = .ok cs) (δ : TyEnv n) (ρ : Env δ l.ctx)
    (u : Term F l.ctx a) (fallback : Term F l.ctx r) {y : Val δ r}
    (hy : (compile R.data u fallback cs).run M δ ρ = some y) :
    ∃ i : Nat, ∃ c src rhs σ, cs[i]? = some c ∧ rows[i]? = some (src, rhs) ∧
      R.resolve l src a = .ok ⟨c.pat, c.linear⟩ ∧ body (c.pat.scope l) rhs = .ok c.body ∧
      c.pat.Matches δ (u.eval M δ ρ) l ρ σ ∧ c.body.eval M δ σ = y ∧
      ∀ j < i, ∀ e, cs[j]? = some e → ¬ ∃ τ, e.pat.Matches δ (u.eval M δ ρ) l ρ τ := by
  obtain ⟨i, hi⟩ := (compile_iff R.data δ ρ u fallback).mp hy
  obtain ⟨⟨c, σ, hc, hm, he⟩, hs⟩ := First.spec δ hi
  obtain ⟨src, rhs, e, hp, hb⟩ := (arms_spec h).2 i c hc
  exact ⟨i, c, src, rhs, σ, hc, e, hp, hb, hm, he, hs⟩

end Silmaril.Logic.Lem.Pattern.Resolver
