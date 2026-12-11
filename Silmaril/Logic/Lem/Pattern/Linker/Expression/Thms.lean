module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Expression

/-! # Source positions, recursive obligations and first-match rules -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration
open Expression (Rows Matrix RowMatrix packed pack)

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {ps : List String} {l : Locals ps.length} {a r : Ty ps.length}
  {R : Resolver M ps.length} {rows : Rows} {body : Surface.Pattern → Resolver.Body F r}

theorem aligned_of_resolved {cs : List (Clause M l a r)}
    (hr : R.armsWith l a r body rows = .ok cs) : Aligned R rows cs := by
  obtain ⟨hlen, h⟩ := Resolver.armsWith_spec hr
  exact ⟨hlen, fun i c hc => let ⟨p, b, hr, hp, _⟩ := h i c hc; ⟨p, b, hr, hp⟩⟩

theorem aligned (m : RowMatrix R l a r body rows) : Aligned R rows m.clauses :=
  aligned_of_resolved m.resolved

theorem Aligned.count {cs : List (Clause M l a r)} (h : Aligned R rows cs) :
    (bodies rows cs).length = rows.length := by simp [bodies, h.1]

/-- The premise at the winning position is precisely that source RHS in its own scope. -/
theorem Aligned.winner {cs : List (Clause M l a r)} (h : Aligned R rows cs)
    {δ : TyEnv ps.length} {ρ : Env δ l.ctx} {x : Val δ a} {i : Nat} {y : Val δ r}
    (hf : First δ ρ x cs i y) :
    ∃ c p rhs σ, rows[i]? = some (p, rhs) ∧ cs[i]? = some c ∧
      R.resolve l p a = .ok ⟨c.pat, c.linear⟩ ∧
      (bodies rows cs)[i]? = some (child (c.pat.scope l) rhs c.body) ∧
      c.pat.Matches δ x l ρ σ ∧ c.body.eval M δ σ = y ∧
      ∀ j < i, ∀ e, cs[j]? = some e → ¬ ∃ τ, e.pat.Matches δ x l ρ τ := by
  obtain ⟨⟨c, σ, hc, hm, he⟩, hs⟩ := First.spec δ hf
  obtain ⟨p, rhs, hr, hp⟩ := h.2 i c hc
  exact ⟨c, p, rhs, σ, hr, hc, hp, by simp [bodies, List.getElem?_zipWith, hr, hc], hm, he, hs⟩

theorem Input.covered {e src} (h : Input R e src rows)
    (u : Term F l.ctx a) {cs : List (Clause M l a r)} (hc : Covers cs) : InputCoverage e u cs := by
  cases h
  · exact hc
  · exact fun δ ρ => (first_exists_iff δ ρ _ cs).mp (hc δ ρ _)

theorem denotes_input {e src} (h : Input R e src rows)
    (u : Term F l.ctx a) (m : RowMatrix R l a r body rows) :
    Denotes R l e (m.atInput u) (child l src u :: bodies rows m.clauses) :=
  .input u m.clauses _ h (aligned m) (h.covered u m.covers) (fun δ ρ => (m.atInput_iff δ ρ u _).mp rfl) m.arities

/-- A proof for the visited input suffices to use its selectors. No
fallback or fictitious extra source arm is needed. -/
theorem denotes_guardedLet {b rhs} (u : Term F l.ctx a) (t : Term F l.ctx r) (c : Clause M l a r)
    (aligned : Aligned R [((Expression.localBinding R b).1, rhs)] [c])
    (arity : TupleArity.Consistent (Rows.arities [((Expression.localBinding R b).1, rhs)]))
    (hit : ∀ δ ρ, (c.pat.test R.data u).eval M δ ρ = true ∧ First δ ρ (u.eval M δ ρ) [c] 0 (t.eval M δ ρ)) :
    Denotes R l (.letIn b rhs) t
      (child l (Expression.localBinding R b).2 u :: bodies [((Expression.localBinding R b).1, rhs)] [c]) :=
  let ok := fun δ ρ => (c.pat.test_iff R.data δ u ρ ρ).mp (hit δ ρ).1
  .input u [c] _ (.letIn ..) aligned (fun δ ρ => ⟨c, .head _, ok δ ρ⟩)
    (fun δ ρ => ⟨0, (hit δ ρ).2⟩) arity

theorem list_matches (p : Pat M (.list a)) (u : Term F l.ctx (.list a))
    {k : Nat} {tests : Cube} (length : HasLength M u k)
    (cube : p.cube = some tests) (spine : tests ⊆ listSpine k) (δ : TyEnv ps.length) (ρ : Env δ l.ctx) :
    ∃ σ, p.Matches δ (u.eval M δ ρ) l ρ σ :=
  Proofs.list_matches p u length cube spine δ ρ

/-- A list of known length satisfies all resolved tests confined to its spine.
The ordinary pattern selectors supply the original body in binder order. -/
theorem list_hit (R : Resolver M ps.length) (c : Clause M l (.list a) r) (u : Term F l.ctx (.list a))
    {k : Nat} {tests : Cube} (length : HasLength M u k)
    (cube : c.pat.cube = some tests) (spine : tests ⊆ listSpine k) (δ : TyEnv ps.length) (ρ : Env δ l.ctx) :
    (c.pat.test R.data u).eval M δ ρ = true ∧
      First δ ρ (u.eval M δ ρ) [c] 0 ((c.pat.feed u (c.pat.close l c.body)).eval M δ ρ) :=
  Proofs.list_hit R c u length cube spine δ ρ

theorem denotes_parameters {e k} {ts : Ctx ps.length (k+1)}
    (h : Parameters e (k+1) rows) (m : RowMatrix R l (packed ts) r body rows) :
    Denotes R l e m.curried (bodies rows m.clauses) :=
  .function ts m.clauses _ h (aligned m) m.covers (fun δ ρ xs => (m.curried_iff δ ρ xs _).mp rfl) m.arities

theorem Denotes.case_arities {src t cs} (h : Denotes R l (.cases src rows) (r := r) t cs) :
    TupleArity.Consistent rows.arities := by
  cases h with
  | input _ _ _ he _ _ _ hg => cases he; exact hg
  | function _ _ _ he _ _ _ hg => cases he; exact hg

/-- All rows have child proofs before checking coverage. -/
theorem resolved_checkedWith {w : World} {ns : Namespace} (go : Surface.Pattern → Recur w ns ps)
    {obs : @Observations w.types} {R : @Resolver w.types obs _ w.runtime ps.length}
    {cs : List (@Clause w.types obs _ _ w.runtime l a r)}
    (hr : letI := w.types; letI := obs; R.armsWith l a r (fun p => Expression.expect (lower (go p)) r) rows = .ok cs) :
    ∀ c ∈ bodies rows cs, Justified w ns c :=
  Proofs.resolved_checkedWith go hr

theorem bodies_checkedWith {w : World} {ns : Namespace} (go : Surface.Pattern → Recur w ns ps)
    {obs : @Observations w.types} {R : @Resolver w.types obs _ w.runtime ps.length}
    (m : RowMatrix R l a r (fun p => Expression.expect (lower (go p)) r) rows) :
    ∀ c ∈ bodies rows m.clauses, Justified w ns c :=
  resolved_checkedWith go m.resolved

theorem bodies_checked {w : World} {ns : Namespace} (go : Recur w ns ps)
    {obs : @Observations w.types} {R : @Resolver w.types obs _ w.runtime ps.length}
    (m : Matrix R l a r (Expression.expect (lower go) r) rows) :
    ∀ c ∈ bodies rows m.clauses, Justified w ns c :=
  bodies_checkedWith (fun _ => go) m

end Silmaril.Logic.Lem.Pattern.Linker
