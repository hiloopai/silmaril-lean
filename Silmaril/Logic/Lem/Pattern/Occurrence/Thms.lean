module

public import Silmaril.Logic.Lem.Pattern.Occurrence.Defs
public import Silmaril.Logic.Lem.Pattern.Occurrence.Names
public import Silmaril.Logic.Lem.Pattern.Partial.Thms
public import Silmaril.Logic.Lem.NameRestriction.Matches
import Silmaril.Proofs.Logic.Lem.Pattern.Occurrence
import Silmaril.Proofs.Logic.Lem.Pattern.Occurrence.Names

/-! # Lexical order, occurrence values and the first matching source row -/

public section
namespace Silmaril.Logic.Lem.Pattern
open Core
variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : Model F}
  {n : Nat} {a : Ty n} {δ : TyEnv n} {l : Locals n}

theorem Pat.occurrences_scope (p : Pat M a) :
    p.occurrences.map (fun t => (t.name, t.type)) = p.scope [] :=
  Proofs.occurrences_scope p

theorem Pat.foldr_occurrences (ps : List (Pat M a)) :
    (ps.foldr Pat.both .wild).occurrences = (ps.map Pat.occurrences).reverse.flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Pat.occurrences, ih]

/-- Element order is fixed by the original vector index. Each
element contributes a block of slots in nearest-first order. -/
theorem VectorFamily.elements_occurrences {w : Nat} (V : VectorFamily M n) (ps : Fin w → Pat M V.elem) :
    (V.elements ps).occurrences =
      (List.ofFn fun i => (ps i).occurrences.map (BindingAt.under (.field (V.index w i).get))).reverse.flatten := by
  rw [VectorFamily.elements, Pat.foldr_occurrences, List.map_ofFn]
  rfl

theorem BindingAt.field_iff {b : Ty n} (f : Field M a b) (d : BindingAt F b) (x : Val δ a) (e : Entry (I := I) δ) :
    (d.under (.field f.get)).Exact M δ x e ↔ d.Exact M δ (f.get.value M δ x) e := by
  simp only [Exact, under, Occurrence.Reads, Shape.rel, exists_eq_left']

theorem Pat.matches_binds (p : Pat M a) {x : Val δ a} {ρ : Env δ l.ctx} {σ : Env δ (p.scope l).ctx}
    (h : p.Matches δ x l ρ σ) : p.Binds δ x l ρ σ :=
  Proofs.binds p h

/-- In particular the compiled projections themselves, applied to the
original input, recover every slot. This includes unused binders. -/
theorem Pat.feed_binds (D : Includes M Data.model) (p : Pat M a) (u : Term F l.ctx a)
    (ρ : Env δ l.ctx) (ok : (p.test D u).eval M δ ρ = true) :
    p.Binds δ (u.eval M δ ρ) l ρ (fun j => (p.feed u (p.close l (.var j))).eval M δ ρ) := by
  obtain ⟨σ, hit⟩ := (p.test_iff D δ u ρ ρ).mp ok
  rw [funext (fun j => p.eval_feed δ u (.var j) ρ σ hit)]
  exact p.matches_binds hit

/-- The lexical name traversal and the typed pattern agree, including
on aliases, shadowing, record order, vector positions and segments. -/
theorem Resolver.resolve_names (R : Resolver M n) {src : Surface.Pattern} {v : {p : Pat M a // p.Linear}}
    (ok : R.resolve l src a = .ok v) :
    (v.val.scope []).map Prod.fst = Expression.namesWith (R.bindsName l) src :=
  Resolver.Proofs.resolve_names R l ok

theorem Resolver.occurrence_names (R : Resolver M n) {src : Surface.Pattern} {v : {p : Pat M a // p.Linear}}
    (ok : R.resolve l src a = .ok v) :
    v.val.occurrences.map BindingAt.name = Expression.namesWith (R.bindsName l) src := by
  rw [← R.resolve_names ok, ← v.val.occurrences_scope, List.map_map]
  rfl

namespace Linker
variable {ps : List String} {l : Locals ps.length} {a r : Ty ps.length}
  {R : Resolver M ps.length} {rows : Expression.Rows} {cs : List (Clause M l a r)}
  {δ : TyEnv ps.length} {ρ : Env δ l.ctx} {x : Val δ a} {i : Nat} {y : Val δ r}

/-- Discharge the binder premise even on unreachable rows by comparing
two lexical traversals, with no assumptions on the generated code. -/
theorem Aligned.names_iff (h : Aligned R rows cs) (reader : Surface.Pattern → List String) :
    List.Forall₂ (fun row c => reader row.1 = (c.pat.scope []).map Prod.fst) rows cs ↔
      ∀ row ∈ rows, reader row.1 = Expression.namesWith (R.bindsName l) row.1 :=
  Pattern.Proofs.names_iff h reader

/-- A name restriction applies to every pattern binder, used or unused,
when the two lexical passes agree on the bare names of these rows. -/
theorem Aligned.allowed (h : Aligned R rows cs) {ns : Elaboration.Namespace} {rs : NameRestriction.Table}
    {ls : List String} {Γ : Ctx ps.length ls.length} (s : SameScope l ls Γ)
    (src : Surface.Expr) (u : Term F l.ctx a) (full : Covers cs)
    (lexical : ∀ row ∈ rows, NameRestriction.rowNames ns ls row.1 = Expression.namesWith (R.bindsName l) row.1)
    (safe : NameRestriction.Safe rs ns ls Γ (.cases (some src) rows) (s.outward (compileTotal R.data u cs full)).erase) :
    ∀ c ∈ cs, ∀ b ∈ c.pat.scope [], NameRestriction.Allowed rs b.2 b.1 :=
  NameRestriction.all_rows src R.data s u full ((h.names_iff (NameRestriction.rowNames ns ls)).mpr lexical) safe

/-- Every slot of the winning body has a unique origin. Earlier rows
must fail even if some of their individual tests succeed. -/
theorem Aligned.first_binds (h : Aligned R rows cs) (win : First δ ρ x cs i y) :
    ∃ c p rhs σ, rows[i]? = some (p,rhs) ∧ cs[i]? = some c ∧
      R.resolve l p a = .ok ⟨c.pat,c.linear⟩ ∧
      (bodies rows cs)[i]? = some (child (c.pat.scope l) rhs c.body) ∧
      c.pat.occurrences.map BindingAt.name = Expression.namesWith (R.bindsName l) p ∧
      c.pat.Matches δ x l ρ σ ∧ c.pat.Binds δ x l ρ σ ∧ c.body.eval M δ σ = y ∧
      ∀ j < i, ∀ e, cs[j]? = some e → ¬ ∃ τ, e.pat.Matches δ x l ρ τ := by
  obtain ⟨c,p,rhs,σ,hp,hc,ok,hb,hit,eq,earlier⟩ := h.winner win
  exact ⟨c,p,rhs,σ,hp,hc,ok,hb,R.occurrence_names ok,hit,c.pat.matches_binds hit,eq,earlier⟩

end Linker

/-- On any hit, the explicit completion value is immaterial. -/
theorem First.returns_iff {r : Ty n} {ρ : Env δ l.ctx} {x : Val δ a}
    {cs : List (Clause M l a r)} {i : Nat} {y : Val δ r} (h : First δ ρ x cs i y) (miss z : Val δ r) :
    Partial.Returns δ ρ x cs miss z ↔ z = y :=
  ⟨fun e => e.hit h, fun e => .inl ⟨i, e.symm ▸ h⟩⟩

/-- All total and opt-in compilations use the same row and value.
Apply `Aligned.first_binds` to recover the actual lexical body. -/
theorem covered_reduction {r : Ty n} (D : Includes M Data.model) (δ : TyEnv n) (ρ : Env δ l.ctx)
    (u : Term F l.ctx a) (cs : List (Clause M l a r)) (ok : covered cs = true) :
    ∃ i y, First δ ρ (u.eval M δ ρ) cs i y ∧
      (∀ other, (compile D u other cs).defined.eval M δ ρ = true ∧
        (compile D u other cs).value.eval M δ ρ = y) ∧
      ∀ miss z, Partial.Returns δ ρ (u.eval M δ ρ) cs miss z ↔ z = y := by
  obtain ⟨i,y,h⟩ := covered_sound ok δ ρ (u.eval M δ ρ)
  exact ⟨i,y,h,fun other => compile_hit D δ ρ u other h, h.returns_iff⟩

/-- Strict admission produces this matrix. For every input, its
compiled function returns the first original body in its exact
environment. Changing the completion cannot change that result. -/
theorem Expression.RowMatrix.reduction {r : Ty n} {R : Resolver M n}
    {body : Surface.Pattern → Resolver.Body F r} {rows : Expression.Rows}
    (m : Expression.RowMatrix R l a r body rows) (δ : TyEnv n) (ρ : Env δ l.ctx) (x : Val δ a) :
    ∃ i : Nat, ∃ c p rhs σ, m.clauses[i]? = some c ∧ rows[i]? = some (p,rhs) ∧
      R.resolve l p a = .ok ⟨c.pat,c.linear⟩ ∧ body p (c.pat.scope l) rhs = .ok c.body ∧
      c.pat.occurrences.map BindingAt.name = Expression.namesWith (R.bindsName l) p ∧
      c.pat.Matches δ x l ρ σ ∧ c.pat.Binds δ x l ρ σ ∧
      (∀ j < i, ∀ e, m.clauses[j]? = some e → ¬ ∃ τ, e.pat.Matches δ x l ρ τ) ∧
      m.fn.eval M δ ρ x = c.body.eval M δ σ ∧
      ∀ miss z, Partial.Returns δ ρ x m.clauses miss z ↔ z = c.body.eval M δ σ := by
  obtain ⟨i,hit⟩ := (m.fn_iff δ ρ x _).mp rfl
  obtain ⟨c,p,rhs,σ,hc,hp,ok,hb,hm,eq,no⟩ := m.winner δ ρ hit
  exact ⟨i,c,p,rhs,σ,hc,hp,ok,hb,R.occurrence_names ok,hm,c.pat.matches_binds hm,no,eq.symm,(eq.symm ▸ hit).returns_iff⟩

end Silmaril.Logic.Lem.Pattern
