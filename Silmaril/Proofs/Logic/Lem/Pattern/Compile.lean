module

public import Silmaril.Logic.Lem.Pattern.Defs
import Silmaril.Logic.Lem.Core.Library.Thms

public section

namespace Silmaril.Logic.Lem.Pattern.Proofs

open Core

variable [TypeModel] [Observations]

variable {F : Fragment} {n d : Nat} {a r : Ty n} {Γ : Ctx n d} {M : Model F}
  (D : Includes M Data.model) (δ : TyEnv n) (γ : Env δ Γ) {l : Locals n}

theorem scope_eq (p : Pat M a) (l : Locals n) : p.scope l = p.scope [] ++ l := by
  induction p generalizing l with
  | wild | bind => rfl
  | via v p ih => exact ih l
  | both p q ip iq =>
    simp only [Pat.scope]
    rw [iq (p.scope l), ip l, iq (p.scope []), List.append_assoc]

private theorem payload_unique {b : Ty n} {s : Shape F a b} (v : View M s)
    {x : Val δ a} {y z : Val δ b} (hy : s.rel M δ x y) (hz : s.rel M δ x z) : y = z := by
  let ρ : Env δ (fun _ : Fin 1 => a) := fun _ => x
  let u : Term F (fun _ : Fin 1 => a) a := .var 0
  exact (((v.law δ ρ u y).mp hy).2.symm).trans ((v.law δ ρ u z).mp hz).2

theorem matches_unique (p : Pat M a) (x : Val δ a) (ρ : Env δ l.ctx)
    {σ τ : Env δ (p.scope l).ctx}
    (h : p.Matches δ x l ρ σ) (k : p.Matches δ x l ρ τ) : σ = τ := by
  induction p generalizing l with
  | wild | bind => exact Eq.trans (Eq.symm h) k
  | via v p ih =>
    obtain ⟨y, hy, h⟩ := h
    obtain ⟨z, hz, k⟩ := k
    cases payload_unique δ v hy hz
    exact ih y ρ h k
  | both p q ip iq =>
    obtain ⟨ν, hp, h⟩ := h
    obtain ⟨μ, kp, k⟩ := k
    cases ip x ρ hp kp
    exact iq x ν h k

theorem first_unique {ρ : Env δ l.ctx} {x : Val δ a} {cs : List (Clause M l a r)}
    {i j : Nat} {y z : Val δ r} (h : First δ ρ x cs i y) (k : First δ ρ x cs j z) :
    i = j ∧ y = z := by
  induction h generalizing j z with
  | @hit c _ _ hp =>
    cases k with
    | hit kp => cases matches_unique δ c.pat x ρ hp kp; exact ⟨rfl, rfl⟩
    | skip hm _ => exact (hm ⟨_, hp⟩).elim
  | skip hm _ ih =>
    cases k with
    | hit hp => exact (hm ⟨_, hp⟩).elim
    | skip _ k => obtain ⟨rfl, rfl⟩ := ih k; exact ⟨rfl, rfl⟩

theorem first_spec {ρ : Env δ l.ctx} {x : Val δ a} {cs : List (Clause M l a r)}
    {i : Nat} {y : Val δ r} (h : First δ ρ x cs i y) :
    (∃ c σ, cs[i]? = some c ∧ c.pat.Matches δ x l ρ σ ∧ c.body.eval M δ σ = y) ∧
      ∀ j < i, ∀ c, cs[j]? = some c → ¬ ∃ σ, c.pat.Matches δ x l ρ σ := by
  induction h with
  | hit hp => exact ⟨⟨_, _, rfl, hp, rfl⟩, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | skip hm _ ih =>
    refine ⟨ih.1, ?_⟩
    intro j hj c hc
    cases j with
    | zero => cases Option.some.inj hc; exact hm
    | succ j => exact ih.2 j (Nat.lt_of_succ_lt_succ hj) c hc

theorem first_exists_iff (ρ : Env δ l.ctx) (x : Val δ a) (cs : List (Clause M l a r)) :
    (∃ i y, First δ ρ x cs i y) ↔ ∃ c ∈ cs, ∃ σ, c.pat.Matches δ x l ρ σ := by
  constructor
  · rintro ⟨_, _, h⟩
    induction h with
    | @hit c _ σ hp => exact ⟨c, .head _, σ, hp⟩
    | skip _ _ ih => obtain ⟨c, hc, h⟩ := ih; exact ⟨c, .tail _ hc, h⟩
  · induction cs with
    | nil => simp
    | cons c cs ih =>
      by_cases e : ∃ σ, c.pat.Matches δ x l ρ σ
      · exact fun _ => let ⟨_, hp⟩ := e; ⟨_, _, .hit hp⟩
      · rintro ⟨c', hc, hp⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (e hp).elim
        · obtain ⟨_, _, h⟩ := ih ⟨c', hc, hp⟩
          exact ⟨_, _, .skip e h⟩

omit [Observations] in
private theorem shape_total {b : Ty n} (s : Shape F a b) (x : Val δ a)
    (h : s.total = true) : ∃ y, s.rel M δ x y := by
  cases s with
  | field get => exact ⟨_, rfl⟩
  | offset k => cases k with
    | zero => exact ⟨x, rfl⟩
    | succ _ => cases h
  | ctor | literal | nil | cons => cases h

theorem irrefutable (p : Pat M a) (x : Val δ a) (ρ : Env δ l.ctx)
    (h : p.irrefutable = true) : ∃ σ, p.Matches δ x l ρ σ := by
  induction p generalizing l with
  | wild | bind => exact ⟨_, rfl⟩
  | via v p ih =>
    obtain ⟨hv, hp⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨y, hy⟩ := shape_total (M := M) δ v.shape x hv
    obtain ⟨σ, e⟩ := ih y ρ hp
    exact ⟨σ, y, hy, e⟩
  | both p q ip iq =>
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨τ, ep⟩ := ip x ρ hp
    obtain ⟨σ, eq⟩ := iq x τ hq
    exact ⟨σ, τ, ep, eq⟩

omit [Observations] in
theorem eval_branch (t : Term F Γ .bool) (yes no : Term F Γ r) :
    (branch D t yes no).eval M δ γ =
      if (show Bool from t.eval M δ γ) then yes.eval M δ γ else no.eval M δ γ := by
  simp only [branch, Term.eval, Term.eval_map, D.agrees]
  rfl

omit [Observations] in
private theorem eval_and (u v : Term F Γ .bool) :
    (branch D u v (.bool false)).eval M δ γ = true ↔
      u.eval M δ γ = true ∧ v.eval M δ γ = true := by
  rw [eval_branch]
  have aux (x y : Bool) : (if x then y else false) = true ↔ x = true ∧ y = true := by
    cases x <;> simp
  exact aux _ _

theorem test_iff (p : Pat M a) (u : Term F Γ a) (ρ : Env δ l.ctx) :
    (p.test D u).eval M δ γ = true ↔ ∃ σ, p.Matches δ (u.eval M δ γ) l ρ σ := by
  induction p generalizing l with
  | wild => exact ⟨fun _ => ⟨ρ, rfl⟩, fun _ => rfl⟩
  | bind => exact ⟨fun _ => ⟨ρ.push _, rfl⟩, fun _ => rfl⟩
  | via v p ih =>
    simp only [Pat.test, eval_and, Pat.Matches, v.law]
    constructor
    · rintro ⟨ht, e⟩
      obtain ⟨σ, hp⟩ := (ih _ ρ).mp e
      exact ⟨σ, _, ⟨ht, rfl⟩, hp⟩
    · rintro ⟨σ, _, ⟨ht, rfl⟩, hp⟩
      exact ⟨ht, (ih _ ρ).mpr ⟨σ, hp⟩⟩
  | both p q ip iq =>
    simp only [Pat.test, eval_and, Pat.Matches]
    constructor
    · rintro ⟨ht, e⟩
      obtain ⟨τ, hp⟩ := (ip u ρ).mp ht
      obtain ⟨σ, hq⟩ := (iq u τ).mp e
      exact ⟨σ, τ, hp, hq⟩
    · rintro ⟨σ, τ, hp, hq⟩
      exact ⟨(ip u ρ).mpr ⟨τ, hp⟩, (iq u τ).mpr ⟨σ, hq⟩⟩

/-- Generalize over two ambient contexts for the two sides of a conjunction. -/
theorem feed_eq (p : Pat M a) (u : Term F Γ a) (f : Term F Γ (p.arrows r))
    (body : Term F (p.scope l).ctx r) (ρ : Env δ l.ctx) (σ : Env δ (p.scope l).ctx)
    (h : p.Matches δ (u.eval M δ γ) l ρ σ)
    (hf : f.eval M δ γ = (p.close l body).eval M δ ρ) :
    (p.feed u f).eval M δ γ = body.eval M δ σ := by
  induction p generalizing l r with
  | wild => cases h; exact hf
  | bind =>
    cases h
    exact congrFun hf (u.eval M δ γ)
  | via v p ih =>
    obtain ⟨y, hv, hp⟩ := h
    obtain ⟨_, rfl⟩ := (v.law δ γ u y).mp hv
    exact ih (v.select u) f body ρ σ hp hf
  | both p q ip iq =>
    obtain ⟨τ, hp, hq⟩ := h
    exact iq u (p.feed u f) body τ σ hq (ip u f (q.close (p.scope l) body) ρ τ hp hf)

variable (ρ : Env δ l.ctx) (u : Term F l.ctx a) (fallback : Term F l.ctx r)
  {cs : List (Clause M l a r)} {i : Nat} {y : Val δ r}

theorem compileWith_hit (lift : {b : Ty n} → Term F l.ctx b → Term F Γ b)
    (ok : ∀ {b : Ty n} (t : Term F l.ctx b), (lift t).eval M δ γ = t.eval M δ ρ)
    (arg : Term F Γ a) (other : Term F Γ r) (h : First δ ρ (arg.eval M δ γ) cs i y) :
    (compileWith D lift arg other cs).defined.eval M δ γ = true ∧
      (compileWith D lift arg other cs).value.eval M δ γ = y := by
  induction h with
  | @hit c _ σ hp =>
    have ht := (test_iff D δ γ c.pat arg ρ).mpr ⟨σ, hp⟩
    simp only [compileWith, eval_branch, ht, ↓reduceIte, Term.eval]
    exact ⟨rfl, feed_eq δ γ c.pat arg _ c.body ρ σ hp (ok _)⟩
  | @skip c _ _ _ hm _ ih =>
    have ht := mt (test_iff D δ γ c.pat arg ρ).mp hm
    simpa only [compileWith, eval_branch, Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte] using ih

theorem compile_hit (h : First δ ρ (u.eval M δ ρ) cs i y) :
    (compile D u fallback cs).defined.eval M δ ρ = true ∧
      (compile D u fallback cs).value.eval M δ ρ = y :=
  compileWith_hit D δ ρ ρ (fun t => t) (fun _ => rfl) u fallback h

theorem compileWith_miss (lift : {b : Ty n} → Term F l.ctx b → Term F Γ b)
    (arg : Term F Γ a) (other : Term F Γ r) (h : ¬ ∃ i y, First δ ρ (arg.eval M δ γ) cs i y) :
    (compileWith D lift arg other cs).defined.eval M δ γ = false ∧
      (compileWith D lift arg other cs).value.eval M δ γ = other.eval M δ γ := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    have hm : ¬ ∃ σ, c.pat.Matches δ (arg.eval M δ γ) l ρ σ :=
      fun ⟨_, hp⟩ => h ⟨_, _, .hit hp⟩
    have ht := mt (test_iff D δ γ c.pat arg ρ).mp hm
    simpa only [compileWith, eval_branch, Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte] using
      ih (fun ⟨_, _, e⟩ => h ⟨_, _, .skip hm e⟩)

theorem compile_miss (h : ¬ ∃ i y, First δ ρ (u.eval M δ ρ) cs i y) :
    (compile D u fallback cs).defined.eval M δ ρ = false ∧
      (compile D u fallback cs).value.eval M δ ρ = fallback.eval M δ ρ :=
  compileWith_miss D δ ρ ρ (fun t => t) u fallback h

theorem compile_iff :
    (compile D u fallback cs).run M δ ρ = some y ↔ ∃ i, First δ ρ (u.eval M δ ρ) cs i y := by
  constructor
  · intro h
    by_cases e : ∃ i v, First δ ρ (u.eval M δ ρ) cs i v
    · obtain ⟨i, v, hv⟩ := e
      obtain ⟨ht, he⟩ := compile_hit D δ ρ u fallback hv
      simp only [Decision.run, ht, ↓reduceIte, he, Option.some.injEq] at h
      exact ⟨i, h ▸ hv⟩
    · obtain ⟨hf, _⟩ := compile_miss D δ ρ u fallback e
      simp [Decision.run, hf] at h
  · rintro ⟨_, hy⟩
    obtain ⟨ht, he⟩ := compile_hit D δ ρ u fallback hy
    simp [Decision.run, ht, he]

end Silmaril.Logic.Lem.Pattern.Proofs
