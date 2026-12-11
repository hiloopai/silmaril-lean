module

public import Silmaril.Logic.Lem.Pattern.Expression.Check
import Silmaril.Proofs.Logic.Lem.Pattern.Compile
import Silmaril.Proofs.Logic.Lem.Pattern.Resolver

public section
namespace Silmaril.Logic.Lem.Pattern.Expression.Proofs

open Core Indreln.Binders

variable {I : TypeModel} {O : @Observations I} {n d k : Nat} {F : Fragment} {M : Model F}
  {Γ : Ctx n d} {l : Locals n} {a r : Ty n} {R : Resolver M n} {body : Surface.Pattern → Resolver.Body F r} {rows : Rows}

theorem fn_iff (m : RowMatrix R l a r body rows) (δ : TyEnv n) (ρ : Env δ l.ctx)
    (x : Val δ a) (y : Val δ r) :
    m.fn.eval M δ ρ x = y ↔ ∃ i, First δ ρ x m.clauses i y := by
  have hit {i z} (e : First δ ρ x m.clauses i z) : m.fn.eval M δ ρ x = z := by
    let shift := Directives.Inline.shift l.ctx a
    have ok {b} (t : Term F l.ctx b) : (rename shift t).eval M δ (ρ.push x) = t.eval M δ ρ :=
      eval_rename M δ t shift (ρ.push x)
    let u : Term F (l.ctx.push a) a := .var 0
    let c := m.clauses.head m.covers.ne_nil
    let v := c.pat.feed u (rename shift (c.pat.close l c.body))
    exact (Pattern.Proofs.compileWith_hit (cs := m.clauses) R.data δ (ρ.push x) ρ
      (rename shift) ok u v e).2
  obtain ⟨i, z, h⟩ := m.covers δ ρ x
  exact ⟨fun e => ⟨i, ((hit h).symm.trans e) ▸ h⟩, fun ⟨_, e⟩ => hit e⟩

theorem eval_currier (D : Includes M Data.model) (δ : TyEnv n) (ρ : Env δ Γ)
    (ts : Ctx n (k+1)) (xs : Env δ ts) (f : Val δ (packed ts) → Val δ r) :
    Curried.uncurry δ ts r ((currier D r ts).eval M δ ρ f) xs = f (pack δ ts xs) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    let rest := Fin.tail ts
    let env := (ρ.push (a := .arr (packed ts) r) f).push (xs 0)
    let g := fun (y : Val δ (packed rest)) => f
      (((Data.pair (ts 0) (packed rest)).map D.hom).eval M δ (env.push y) (xs 0) y)
    change Curried.uncurry δ rest r ((currier D r rest).eval M δ env g) (Fin.tail xs) = _
    refine (ih env rest (Fin.tail xs) g).trans ?_
    unfold g
    erw [Includes.eval, Data.eval_pair]
    rfl

private theorem bound {α β : Type} {x : Result α} {f : α → Result β} {z : β}
    (h : (x >>= f) = .ok z) : ∃ v, x = .ok v ∧ f v = .ok z := by
  cases x with
  | error => cases h
  | ok v => exact ⟨v, rfl, h⟩

variable {go : Lower F n} {s : Surface.Span} {e : Surface.Expr} {hint : Option (Ty n)}
  {C : Context (O := O) M n} {t : Term F l.ctx r} {fuel : Nat}

theorem check_synth (h : C.check fuel r l e = .ok t) :
    C.synth fuel l e (some r) = .ok ⟨r, t⟩ := by
  unfold Context.check expect at h
  obtain ⟨⟨a, v⟩, he, hv⟩ := bound h
  dsimp only at hv
  split at hv
  · subst a; cases hv; exact he
  · cases hv

theorem inferred_spec {q : Inference.Expr F l.length}
    (h : inferred l q hint s = .ok ⟨r, t⟩) :
    Inference.forget t.erase = q ∧ Inference.Unambiguous l.ctx q r := by
  unfold inferred at h
  obtain ⟨a, _, ha⟩ := bound h
  cases ht : Inference.check l.ctx q a <;> rw [ht] at ha <;> cases ha
  exact (Inference.check_eq_some_iff t).mp ht

private theorem matchInput_spec {u : Typed F l}
    (h : matchInput R go l u rows s hint = .ok ⟨r, t⟩) :
    ∃ m : Matrix R l u.1 r (expect go r) rows, t = m.atInput u.2 := by
  unfold matchInput at h
  obtain ⟨b, _, h⟩ := bound h
  obtain ⟨m, _, h⟩ := bound h
  cases h
  exact ⟨m, rfl⟩

theorem match_spec (h : C.synth (fuel+1) l ⟨s, .cases (some e) rows⟩ hint = .ok ⟨r, t⟩) :
    ∃ u : Typed F l, C.synth fuel l e none = .ok u ∧
      ∃ m : Matrix C.resolver l u.1 r (C.check fuel r) rows, t = m.atInput u.2 := by
  change (C.synth fuel l e none >>= fun u =>
    matchInput C.resolver (C.synth fuel) l u rows s hint) = _ at h
  obtain ⟨u, hu, hm⟩ := bound h
  exact ⟨u, hu, matchInput_spec hm⟩

theorem let_spec {b : Surface.Binding Surface.Expr}
    (h : C.synth (fuel+1) l ⟨s, .letIn b e⟩ hint = .ok ⟨r, t⟩) :
    let (p, rhs) := localBinding C.resolver b
    ∃ u : Typed F l, C.synth fuel l rhs (annotated C.resolver p) = .ok u ∧
      ∃ m : Matrix C.resolver l u.1 r (C.check fuel r) [(p, e)], t = m.atInput u.2 := by
  let p := (localBinding C.resolver b).1
  let rhs := (localBinding C.resolver b).2
  change (C.synth fuel l rhs (annotated C.resolver p) >>= fun u =>
    matchInput C.resolver (C.synth fuel) l u [(p, e)] s hint) = _ at h
  obtain ⟨u, hu, hm⟩ := bound h
  exact ⟨u, hu, matchInput_spec hm⟩

private theorem function_spec {ts : Ctx n (k+1)} {v : Typed F l}
    (h : function R go l ts rows s hint = .ok v) :
    ∃ b, ∃ m : Matrix R l (packed ts) b (expect go b) rows, v = ⟨_, m.curried⟩ := by
  unfold function at h
  obtain ⟨b, _, h⟩ := bound h
  obtain ⟨m, _, h⟩ := bound h
  exact ⟨b, m, (Except.ok.inj h).symm⟩

theorem lambda_spec {p : Surface.Pattern} {ps : List Surface.Pattern} {v : Typed F l}
    (h : C.synth (fuel+1) l ⟨s, .lambda (p :: ps) e⟩ hint = .ok v) :
    ∃ ts : Ctx n (ps.length+1), ∃ b,
      ∃ m : Matrix C.resolver l (packed ts) b (C.check fuel b) [(params p ps, e)],
        v = ⟨_, m.curried⟩ := by
  change (domains C.resolver (p :: ps) hint >>= fun (ts, r) =>
    function C.resolver (C.synth fuel) l ts [(params p ps, e)] s r) = _ at h
  obtain ⟨⟨ts, _⟩, _, hm⟩ := bound h
  exact ⟨ts, function_spec hm⟩

theorem cases_spec {v : Typed F l}
    (h : C.synth (fuel+1) l ⟨s, .cases none rows⟩ hint = .ok v) :
    ∃ ts : Ctx n 1, ∃ b,
      ∃ m : Matrix C.resolver l (packed ts) b (C.check fuel b) rows, v = ⟨_, m.curried⟩ := by
  cases rows with
  | nil => cases h
  | cons row rest =>
    obtain ⟨p, rhs⟩ := row
    change (domains C.resolver [p] hint >>= fun (ts, r) =>
      function C.resolver (C.synth fuel) l ts ((p, rhs) :: rest) s r) = _ at h
    obtain ⟨⟨ts, _⟩, _, hm⟩ := bound h
    exact ⟨ts, function_spec hm⟩

theorem clauses_spec {name : String} {ts : Ctx n (k+1)} {bs : List (Surface.Binding Surface.Expr)}
    {v : Term F l.ctx (Ty.arrows ts r)} (h : C.clauses fuel l name ts r bs = .ok v) :
    ∃ rows, clauseRows name (k+1) bs = .ok rows ∧
      ∃ m : Matrix C.resolver l (packed ts) r (C.check fuel r) rows, v = m.curried := by
  cases bs with
  | nil => cases h
  | cons b rest =>
    unfold Context.clauses at h
    dsimp only at h
    obtain ⟨rows, hr, hm⟩ := bound h
    obtain ⟨m, _, hv⟩ := bound hm
    exact ⟨rows, hr, m, (Except.ok.inj hv).symm⟩

theorem clauseRows_spec {name : String} {arity : Nat} {bs : List (Surface.Binding Surface.Expr)}
    (h : clauseRows name arity bs = .ok rows) :
    bs.length = rows.length ∧ ∀ (i : Nat) src rhs, rows[i]? = some (src, rhs) →
      ∃ b x p ps, bs[i]? = some b ∧ b.head = .function x (p :: ps) ∧ x.val = name ∧
        ps.length + 1 = arity ∧ src = params p ps ∧ rhs = Elaboration.annotate b.annotation b.body := by
  have eq := Pattern.Proofs.mapM_ok (clauseRow name arity) bs h
  refine ⟨by simpa using congrArg List.length eq, ?_⟩
  intro i src rhs hr
  have e := congrArg (fun xs => xs[i]?) eq
  simp only [List.getElem?_map, hr, Option.map_some] at e
  obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp e
  unfold clauseRow at he
  split at he
  · rename_i x p ps hx
    split at he
    · cases he
    · rename_i ok
      simp at ok
      cases he
      exact ⟨b, x, p, ps, hb, hx, ok.1, ok.2, rfl, rfl⟩
  · cases he

theorem identifier_spec {p : Surface.Path} {q : Inference.Expr F l.length}
    (h : C.identifier l p = .ok q) :
    (∃ i, l.lookup p.root.val = some i ∧ p.rest = [] ∧ q = .var i) ∨
    (l.lookup p.root.val = none ∧ ∃ key sym, C.ns.Resolves (Elaboration.components p) key ∧
      C.lookup key = some sym ∧ q = .global sym.2) := by
  unfold Context.identifier at h
  cases hl : l.lookup p.root.val with
  | some i =>
    rw [hl] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i ok
      cases h
      exact .inl ⟨i, rfl, by simpa using ok, rfl⟩
  | none =>
    rw [hl] at h
    dsimp only at h
    obtain ⟨⟨key, hk⟩, _, he⟩ := bound h
    dsimp only at he
    cases hv : C.lookup key <;> rw [hv] at he <;> cases he
    exact .inr ⟨rfl, key, _, hk, hv, rfl⟩

end Silmaril.Logic.Lem.Pattern.Expression.Proofs
