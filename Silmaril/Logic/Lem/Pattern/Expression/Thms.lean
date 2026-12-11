module

public import Silmaril.Logic.Lem.Pattern.Expression.Check
public import Silmaril.Logic.Lem.Pattern.ToHOL.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Expression

/-! # First-match semantics of elaborated Lem expressions and curried clauses -/

public section
namespace Silmaril.Logic.Lem.Pattern.Expression

open Core

variable {I : TypeModel} {O : @Observations I} {n k : Nat} {F : Fragment} {M : Model F}
  {l : Locals n} {a r : Ty n} {R : Resolver M n} {body : Surface.Pattern → Resolver.Body F r} {rows : Rows}

/-- Even unreachable rows constrain the source tuple arity at a shared position. -/
theorem Rows.agree {p q x y pos i j} (h : TupleArity.Consistent rows.arities)
    (hp : (p, x) ∈ rows) (hq : (q, y) ∈ rows)
    (hi : (pos, i) ∈ TupleArity.ofPattern p) (hj : (pos, j) ∈ TupleArity.ofPattern q) : i = j :=
  h pos i j (List.mem_flatMap.mpr ⟨_, hp, hi⟩) (List.mem_flatMap.mpr ⟨_, hq, hj⟩)

theorem Rows.tuple_lengths {s t ps qs x y} (h : TupleArity.Consistent rows.arities)
    (hp : (⟨s, .tuple ps⟩, x) ∈ rows) (hq : (⟨t, .tuple qs⟩, y) ∈ rows) : ps.length = qs.length :=
  Rows.agree h hp hq (TupleArity.root_iff.mpr rfl) (TupleArity.root_iff.mpr rfl)

section Semantics

variable (m : RowMatrix R l a r body rows) (δ : TyEnv n) (ρ : Env δ l.ctx)

theorem RowMatrix.atInput_iff (u : Term F l.ctx a) (y : Val δ r) :
    (m.atInput u).eval M δ ρ = y ↔ ∃ i, First δ ρ (u.eval M δ ρ) m.clauses i y :=
  compileTotal_iff R.data δ ρ u m.covers

theorem RowMatrix.fn_iff (x : Val δ a) (y : Val δ r) :
    m.fn.eval M δ ρ x = y ↔ ∃ i, First δ ρ x m.clauses i y :=
  Proofs.fn_iff m δ ρ x y

/-- Exhibit the source arm at the winning index and rule out every earlier clause. -/
theorem RowMatrix.winner {x : Val δ a} {y : Val δ r} {i : Nat}
    (h : First δ ρ x m.clauses i y) :
    ∃ c src rhs σ, m.clauses[i]? = some c ∧ rows[i]? = some (src, rhs) ∧
      R.resolve l src a = .ok ⟨c.pat, c.linear⟩ ∧ body src (c.pat.scope l) rhs = .ok c.body ∧
      c.pat.Matches δ x l ρ σ ∧ c.body.eval M δ σ = y ∧
      ∀ j < i, ∀ e, m.clauses[j]? = some e → ¬ ∃ τ, e.pat.Matches δ x l ρ τ := by
  obtain ⟨⟨c, σ, hc, hm, he⟩, hs⟩ := First.spec δ h
  obtain ⟨src, rhs, e, hp, hb⟩ := (Resolver.armsWith_spec m.resolved).2 i c hc
  exact ⟨c, src, rhs, σ, hc, e, hp, hb, hm, he, hs⟩

end Semantics

/-- The currier uses source order even when a parameter is itself a product. -/
theorem eval_currier {d} {Γ : Ctx n d} (D : Includes M Data.model) (δ : TyEnv n) (ρ : Env δ Γ)
    (ts : Ctx n (k+1)) (xs : Env δ ts) (f : Val δ (packed ts) → Val δ r) :
    Curried.uncurry δ ts r ((currier D r ts).eval M δ ρ f) xs = f (pack δ ts xs) :=
  Proofs.eval_currier D δ ρ ts xs f

variable {ts : Ctx n (k+1)}

/-- The relation uses the outer environment before introduction of any Core argument. -/
theorem RowMatrix.curried_iff (m : RowMatrix R l (packed ts) r body rows) (δ : TyEnv n)
    (ρ : Env δ l.ctx) (xs : Env δ ts) (y : Val δ r) :
    Curried.uncurry δ ts r (m.curried.eval M δ ρ) xs = y ↔
      ∃ i, First δ ρ (pack δ ts xs) m.clauses i y := by
  change Curried.uncurry δ ts r ((currier R.data r ts).eval M δ ρ (m.fn.eval M δ ρ)) xs = y ↔ _
  erw [eval_currier]
  exact m.fn_iff δ ρ _ y

open Core.ToHOL in
/-- Applying the compiled function in the induced HOL model agrees with the source winner. -/
theorem RowMatrix.apps_hol_iff (m : RowMatrix R l (packed ts) r body rows) (δ : TyEnv n)
    (ρ : Env δ l.ctx) (xs : ∀ i, Term F l.ctx (ts i)) (free : @HOL.FreeEnv _ (families F δ))
    (z : @HOL.DenoteTy _ (families F δ) (ty F r)) :
    @HOL.Eval _ _ (families F δ) (primitives M δ) _ (ctx F l.ctx) free (env F δ ρ)
      (term (Term.apps m.curried xs).erase) (ty F r) z ↔
      ∃ i y, First δ ρ (pack δ ts fun j => (xs j).eval M δ ρ) m.clauses i y ∧ z = encode F δ r y := by
  rw [eval_iff, Term.eval_apps]
  exact ⟨fun e => let ⟨i, hi⟩ := (m.curried_iff δ ρ _ _).mp rfl; ⟨i, _, hi, e⟩,
    fun ⟨_, _, hi, e⟩ => e.trans (congrArg _ ((m.curried_iff δ ρ _ _).mpr ⟨_, hi⟩).symm)⟩

section Uniform
variable {body : Resolver.Body F r} (m : Matrix R l a r body rows) (δ : TyEnv n) (ρ : Env δ l.ctx)

theorem Matrix.atInput_iff (u : Term F l.ctx a) (y : Val δ r) :
    (m.atInput u).eval M δ ρ = y ↔ ∃ i, First δ ρ (u.eval M δ ρ) m.clauses i y :=
  RowMatrix.atInput_iff m δ ρ u y

theorem Matrix.fn_iff (x : Val δ a) (y : Val δ r) :
    m.fn.eval M δ ρ x = y ↔ ∃ i, First δ ρ x m.clauses i y :=
  RowMatrix.fn_iff m δ ρ x y

theorem Matrix.winner {x : Val δ a} {y : Val δ r} {i : Nat}
    (h : First δ ρ x m.clauses i y) :
    ∃ c src rhs σ, m.clauses[i]? = some c ∧ rows[i]? = some (src, rhs) ∧
      R.resolve l src a = .ok ⟨c.pat, c.linear⟩ ∧ body (c.pat.scope l) rhs = .ok c.body ∧
      c.pat.Matches δ x l ρ σ ∧ c.body.eval M δ σ = y ∧
      ∀ j < i, ∀ e, m.clauses[j]? = some e → ¬ ∃ τ, e.pat.Matches δ x l ρ τ :=
  RowMatrix.winner m δ ρ h

theorem Matrix.curried_iff (m : Matrix R l (packed ts) r body rows) (δ : TyEnv n)
    (ρ : Env δ l.ctx) (xs : Env δ ts) (y : Val δ r) :
    Curried.uncurry δ ts r (m.curried.eval M δ ρ) xs = y ↔
      ∃ i, First δ ρ (pack δ ts xs) m.clauses i y :=
  RowMatrix.curried_iff m δ ρ xs y

open Core.ToHOL in
theorem Matrix.apps_hol_iff (m : Matrix R l (packed ts) r body rows) (δ : TyEnv n)
    (ρ : Env δ l.ctx) (xs : ∀ i, Term F l.ctx (ts i)) (free : @HOL.FreeEnv _ (families F δ))
    (z : @HOL.DenoteTy _ (families F δ) (ty F r)) :
    @HOL.Eval _ _ (families F δ) (primitives M δ) _ (ctx F l.ctx) free (env F δ ρ)
      (term (Term.apps m.curried xs).erase) (ty F r) z ↔
      ∃ i y, First δ ρ (pack δ ts fun j => (xs j).eval M δ ρ) m.clauses i y ∧ z = encode F δ r y :=
  RowMatrix.apps_hol_iff m δ ρ xs free z

end Uniform

variable {s : Surface.Span} {e : Surface.Expr} {hint : Option (Ty n)}
  {C : Context (O := O) M n} {t : Term F l.ctx r} {fuel : Nat}

theorem Context.check_synth (h : C.check fuel r l e = .ok t) :
    C.synth fuel l e (some r) = .ok ⟨r, t⟩ :=
  Proofs.check_synth h

theorem Context.identifier_spec {p : Surface.Path} {q : Inference.Expr F l.length}
    (h : C.identifier l p = .ok q) :
    (∃ i, l.lookup p.root.val = some i ∧ p.rest = [] ∧ q = .var i) ∨
    (l.lookup p.root.val = none ∧ ∃ key sym, C.ns.Resolves (Elaboration.components p) key ∧
      C.lookup key = some sym ∧ q = .global sym.2) :=
  Proofs.identifier_spec h

theorem inferred_spec {q : Inference.Expr F l.length}
    (h : inferred l q hint s = .ok ⟨r, t⟩) :
    Inference.forget t.erase = q ∧ Inference.Unambiguous l.ctx q r :=
  Proofs.inferred_spec h

theorem Context.match_spec (h : C.synth (fuel+1) l ⟨s, .cases (some e) rows⟩ hint = .ok ⟨r, t⟩) :
    ∃ u : Typed F l, C.synth fuel l e none = .ok u ∧
      ∃ m : Matrix C.resolver l u.1 r (C.check fuel r) rows, t = m.atInput u.2 :=
  Proofs.match_spec h

theorem Context.let_spec {b : Surface.Binding Surface.Expr}
    (h : C.synth (fuel+1) l ⟨s, .letIn b e⟩ hint = .ok ⟨r, t⟩) :
    let (p, rhs) := localBinding C.resolver b
    ∃ u : Typed F l, C.synth fuel l rhs (annotated C.resolver p) = .ok u ∧
      ∃ m : Matrix C.resolver l u.1 r (C.check fuel r) [(p, e)], t = m.atInput u.2 :=
  Proofs.let_spec h

theorem Context.lambda_spec {p : Surface.Pattern} {ps : List Surface.Pattern} {v : Typed F l}
    (h : C.synth (fuel+1) l ⟨s, .lambda (p :: ps) e⟩ hint = .ok v) :
    ∃ ts : Ctx n (ps.length+1), ∃ b,
      ∃ m : Matrix C.resolver l (packed ts) b (C.check fuel b) [(params p ps, e)],
        v = ⟨_, m.curried⟩ :=
  Proofs.lambda_spec h

theorem Context.cases_spec {v : Typed F l}
    (h : C.synth (fuel+1) l ⟨s, .cases none rows⟩ hint = .ok v) :
    ∃ ts : Ctx n 1, ∃ b,
      ∃ m : Matrix C.resolver l (packed ts) b (C.check fuel b) rows, v = ⟨_, m.curried⟩ :=
  Proofs.cases_spec h

theorem clauseRows_spec {name : String} {arity : Nat} {bs : List (Surface.Binding Surface.Expr)}
    (h : clauseRows name arity bs = .ok rows) :
    bs.length = rows.length ∧ ∀ (i : Nat) src rhs, rows[i]? = some (src, rhs) →
      ∃ b x p ps, bs[i]? = some b ∧ b.head = .function x (p :: ps) ∧ x.val = name ∧
        ps.length + 1 = arity ∧ src = params p ps ∧ rhs = Elaboration.annotate b.annotation b.body :=
  Proofs.clauseRows_spec h

theorem Context.clauses_spec {name : String} {ts : Ctx n (k+1)} {bs : List (Surface.Binding Surface.Expr)}
    {v : Term F l.ctx (Ty.arrows ts r)} (h : C.clauses fuel l name ts r bs = .ok v) :
    ∃ rows, clauseRows name (k+1) bs = .ok rows ∧
      ∃ m : Matrix C.resolver l (packed ts) r (C.check fuel r) rows, v = m.curried :=
  Proofs.clauses_spec h

end Silmaril.Logic.Lem.Pattern.Expression
