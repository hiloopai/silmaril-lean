module

public import Silmaril.Logic.Lem.Pattern.Coverage.Thms
public import Silmaril.Logic.Lem.Core.Library.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Compile

/-! # Denotation of pattern tests, bindings and ordered clauses -/

public section

namespace Silmaril.Logic.Lem.Pattern

open Core

variable [TypeModel] [Observations] {F G : Fragment} {n d : Nat} {a r : Ty n} {Γ : Ctx n d}
  {M : Model F} {N : Model G} (D : Includes M Data.model) (δ : TyEnv n) {l : Locals n}

omit [Observations] in
@[simp] theorem Includes.eval (I : Includes M N) (t : Term G Γ a) (γ : Env δ Γ) :
    (t.map I.hom).eval M δ γ = t.eval N δ γ := by rw [Term.eval_map, I.agrees]

omit [TypeModel] in
theorem Locals.lookup_iff (l : Locals n) (name : String) (i : Fin l.length) :
    l.lookup name = some i ↔
      l[i].1 = name ∧ ∀ j : Fin l.length, j < i → l[j].1 ≠ name := by
  simp only [Locals.lookup, List.findFinIdx?_eq_some_iff, beq_iff_eq]

omit [TypeModel] in
theorem Locals.ctx_get (l : Locals n) (i : Fin l.length) : l.ctx i = l[i].2 := by
  induction l with
  | nil => exact i.elim0
  | cons _ _ ih => exact Fin.cases rfl (fun j => ih j) i

theorem Pat.scope_eq (p : Pat M a) (l : Locals n) : p.scope l = p.scope [] ++ l :=
  Proofs.scope_eq p l

theorem Pat.matches_unique (p : Pat M a) (x : Val δ a) (ρ : Env δ l.ctx)
    {σ τ : Env δ (p.scope l).ctx}
    (h : p.Matches δ x l ρ σ) (k : p.Matches δ x l ρ τ) : σ = τ :=
  Proofs.matches_unique δ p x ρ h k

theorem Pat.test_iff (p : Pat M a) (u : Term F Γ a) (γ : Env δ Γ) (ρ : Env δ l.ctx) :
    (p.test D u).eval M δ γ = true ↔ ∃ σ, p.Matches δ (u.eval M δ γ) l ρ σ :=
  Proofs.test_iff D δ γ p u ρ

theorem Pat.eval_feed (p : Pat M a) (u : Term F l.ctx a)
    (body : Term F (p.scope l).ctx r) (ρ : Env δ l.ctx) (σ : Env δ (p.scope l).ctx)
    (h : p.Matches δ (u.eval M δ ρ) l ρ σ) :
    (p.feed u (p.close l body)).eval M δ ρ = body.eval M δ σ :=
  Proofs.feed_eq δ ρ p u _ body ρ σ h rfl

theorem Pat.matches_of_irrefutable (p : Pat M a) (x : Val δ a) (ρ : Env δ l.ctx)
    (h : p.irrefutable = true) : ∃ σ, p.Matches δ x l ρ σ :=
  Proofs.irrefutable δ p x ρ h

theorem First.unique {ρ : Env δ l.ctx} {x : Val δ a} {cs : List (Clause M l a r)}
    {i j : Nat} {y z : Val δ r} (h : First δ ρ x cs i y) (k : First δ ρ x cs j z) :
    i = j ∧ y = z :=
  Proofs.first_unique δ h k

theorem First.spec {ρ : Env δ l.ctx} {x : Val δ a} {cs : List (Clause M l a r)}
    {i : Nat} {y : Val δ r} (h : First δ ρ x cs i y) :
    (∃ c σ, cs[i]? = some c ∧ c.pat.Matches δ x l ρ σ ∧ c.body.eval M δ σ = y) ∧
      ∀ j < i, ∀ c, cs[j]? = some c → ¬ ∃ σ, c.pat.Matches δ x l ρ σ :=
  Proofs.first_spec δ h

theorem first_exists_iff (ρ : Env δ l.ctx) (x : Val δ a) (cs : List (Clause M l a r)) :
    (∃ i y, First δ ρ x cs i y) ↔ ∃ c ∈ cs, ∃ σ, c.pat.Matches δ x l ρ σ :=
  Proofs.first_exists_iff δ ρ x cs

variable (ρ : Env δ l.ctx) (u : Term F l.ctx a) (fallback : Term F l.ctx r)
  {cs : List (Clause M l a r)} {i : Nat} {y : Val δ r}

theorem compileWith_hit (γ : Env δ Γ) (lift : {b : Ty n} → Term F l.ctx b → Term F Γ b)
    (ok : ∀ {b : Ty n} (t : Term F l.ctx b), (lift t).eval M δ γ = t.eval M δ ρ)
    (arg : Term F Γ a) (other : Term F Γ r) (h : First δ ρ (arg.eval M δ γ) cs i y) :
    (compileWith D lift arg other cs).defined.eval M δ γ = true ∧
      (compileWith D lift arg other cs).value.eval M δ γ = y :=
  Proofs.compileWith_hit D δ γ ρ lift ok arg other h

theorem compileWith_miss (γ : Env δ Γ) (lift : {b : Ty n} → Term F l.ctx b → Term F Γ b)
    (arg : Term F Γ a) (other : Term F Γ r) (h : ¬ ∃ i y, First δ ρ (arg.eval M δ γ) cs i y) :
    (compileWith D lift arg other cs).defined.eval M δ γ = false ∧
      (compileWith D lift arg other cs).value.eval M δ γ = other.eval M δ γ :=
  Proofs.compileWith_miss D δ γ ρ lift arg other h

theorem compile_hit (h : First δ ρ (u.eval M δ ρ) cs i y) :
    (compile D u fallback cs).defined.eval M δ ρ = true ∧
      (compile D u fallback cs).value.eval M δ ρ = y :=
  Proofs.compile_hit D δ ρ u fallback h

theorem compile_miss (h : ¬ ∃ i y, First δ ρ (u.eval M δ ρ) cs i y) :
    (compile D u fallback cs).defined.eval M δ ρ = false ∧
      (compile D u fallback cs).value.eval M δ ρ = fallback.eval M δ ρ :=
  Proofs.compile_miss D δ ρ u fallback h

/-- The partial result agrees exactly with the relational winner for any fallback. -/
theorem compile_iff :
    (compile D u fallback cs).run M δ ρ = some y ↔ ∃ i, First δ ρ (u.eval M δ ρ) cs i y :=
  Proofs.compile_iff D δ ρ u fallback

theorem compile_none_iff :
    (compile D u fallback cs).run M δ ρ = none ↔ ¬ ∃ c ∈ cs, ∃ σ,
      c.pat.Matches δ (u.eval M δ ρ) l ρ σ := by
  rw [← first_exists_iff, Option.eq_none_iff_forall_ne_some]
  simp only [ne_eq, compile_iff, not_exists, forall_comm (α := Nat)]

/-- A coverage proof licenses using just the total value term. -/
theorem Covers.total (h : Covers cs) :
    ∃ i, First δ ρ (u.eval M δ ρ) cs i ((compile D u fallback cs).value.eval M δ ρ) := by
  obtain ⟨i, _, e⟩ := h δ ρ (u.eval M δ ρ)
  exact ⟨i, (compile_hit D δ ρ u fallback e).2.symm ▸ e⟩

theorem Covers.independent (h : Covers cs) (other : Term F l.ctx r) :
    (compile D u fallback cs).value.eval M δ ρ = (compile D u other cs).value.eval M δ ρ := by
  obtain ⟨_, _, e⟩ := h δ ρ (u.eval M δ ρ)
  exact (compile_hit D δ ρ u fallback e).2.trans (compile_hit D δ ρ u other e).2.symm

/-- Every Core type and context is inhabited, even at a nominal head. -/
theorem Covers.ne_nil (h : Covers cs) : cs ≠ [] := by
  let δ : TyEnv n := fun _ => ⟨Unit, ()⟩
  obtain ⟨_, _, e⟩ := h δ (fun i => ((l.ctx i).denote δ).point) (a.denote δ).point
  rintro rfl; cases e

/-- Compile a covered match without requiring a target-specific undefined constant.
The total projections of the first row supply unreachable fallback code. -/
@[expose] def compileTotal (D : Includes M Data.model) (u : Term F l.ctx a)
    (cs : List (Clause M l a r)) (h : Covers cs) : Term F l.ctx r :=
  let c := cs.head h.ne_nil
  (compile D u (c.pat.feed u (c.pat.close l c.body)) cs).value

theorem compileTotal_iff (h : Covers cs) :
    (compileTotal D u cs h).eval M δ ρ = y ↔ ∃ i, First δ ρ (u.eval M δ ρ) cs i y :=
  ⟨fun e => e ▸ h.total D δ ρ u _, fun ⟨_, e⟩ => (compile_hit D δ ρ u _ e).2⟩

/-- Automatic admission is deliberately conservative. Clients can provide another proof. -/
@[expose] def compileTotal? (D : Includes M Data.model) (u : Term F l.ctx a)
    (cs : List (Clause M l a r)) : Option (Term F l.ctx r) :=
  if h : covered cs = true then some (compileTotal D u cs (covered_sound h))
  else none

theorem compileTotal?_sound {t : Term F l.ctx r} (h : compileTotal? D u cs = some t) :
    Covers cs ∧ ∃ i, First δ ρ (u.eval M δ ρ) cs i (t.eval M δ ρ) := by
  unfold compileTotal? at h
  split at h <;> cases h
  exact ⟨covered_sound ‹_›, (compileTotal_iff D δ ρ u _).mp rfl⟩

end Silmaril.Logic.Lem.Pattern
