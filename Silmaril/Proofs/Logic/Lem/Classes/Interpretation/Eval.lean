module

public import Silmaril.Logic.Lem.Classes.Interpretation.Defs
public import Silmaril.Logic.Lem.Classes.Passing.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Proofs
open Core Indreln.Binders

variable {T : TypeModel} {F : Fragment} {n d k : Nat} {M : Model F} {δ : TyEnv n}
  {Γ : Ctx n d} {Δ : Ctx n k} {a : Ty n} {rs : List (Entry F)} {ops : Hom Data.fragment F}

private theorem eval_cast {b : Ty n} (h : a = b) (t : Term F Γ a) (ρ : Env δ Γ) :
    (h ▸ t : Term F Γ b).eval M δ ρ = h ▸ t.eval M δ ρ := by cases h; rfl

theorem eval_invoke (q : Qualified) (c : F.Const q.lower) (σ : Fin q.plain.arity → Ty n)
    (ds : ∀ i, Term F Γ (q.domains σ i)) (ρ : Env δ Γ) :
    (q.apply c σ ds).eval M δ ρ = q.invoke M δ c σ (fun i => (ds i).eval M δ ρ) := by
  rw [Qualified.eval_apply]
  unfold Qualified.invoke Ref.term
  erw [eval_cast]
  rfl

theorem eval_lower {s : Core.Scheme} (hm : M.reduct ops = Data.model) (c : Symbol F s)
    (σ : Fin s.arity → Ty n) (ds : ∀ i, Term F Γ (c.signature.domains σ i)) (ρ : Env δ Γ) :
    (c.lower ops σ ds).eval M δ ρ = c.meaning M δ σ (fun i => (ds i).eval M δ ρ) := by
  cases c with
  | plain _ => rfl
  | qualified q c => exact eval_invoke q c σ ds ρ
  | method c i =>
    unfold Symbol.lower Symbol.meaning
    erw [eval_cast, Dictionary.project_eval M δ ρ ops hm]
    rfl
  | inlineMethod c i alt =>
    by_cases hp : isParam (σ (0 : Fin 1))
    · simp only [Symbol.lower, Symbol.meaning, hp, ↓reduceIte]
      exact eval_invoke _ alt σ ds ρ
    · simp only [Symbol.lower, Symbol.meaning, hp, Bool.false_eq_true, ↓reduceIte]
      erw [eval_cast, Dictionary.project_eval M δ ρ ops hm]
      rfl

theorem interpret {g : Goal n} {p : Evidence F g} {t : Term F Γ g.dict} {env : Given F Γ}
    (h : Builds env p t) (ρ : Env δ Γ) :
    p.interpret M δ (fun q => (env q).map fun u => u.eval M δ ρ) = some (t.eval M δ ρ) := by
  induction h with
  | need _ ht => simp [Evidence.interpret, ht]
  | use r σ eq cs xs _ ih =>
    apply Option.bind_eq_some_iff.mpr
    refine ⟨_, (collect_eq_some_iff _ _).mpr ih, ?_⟩
    unfold Entry.call
    erw [eval_cast, eval_invoke]
    rfl

theorem values_env (b : Bindings Δ) (ρ : Env δ Δ) :
    (fun p => (b.env p).map fun t => t.eval M δ ρ) = b.values ρ := by
  funext p
  unfold Bindings.env Bindings.values
  cases b p with
  | none => rfl
  | some i => exact congrArg some (eval_cast i.2 (.var i.1) ρ)

private theorem slot_trans {a b c : Ty n} (e : a = b) (h : b = c) (v : Val δ a) :
    (e.trans h ▸ v : Val δ c) = h ▸ (e ▸ v : Val δ b) := by cases e; cases h; rfl

theorem values_rename (b : Bindings Γ) (r : Ren Γ Δ) (ρ : Env δ Δ) :
    (b.rename r).values ρ = b.values (r.pull ρ) := by
  funext p
  unfold Bindings.values Bindings.rename
  cases b p with
  | none => rfl
  | some i => exact congrArg some (slot_trans (r i.1).2 i.2 (ρ (r i.1).1))

theorem values_push (b : Bindings Δ) (ρ : Env δ Δ) (x : Val δ a) :
    (b.push a).values (ρ.push x) = b.values ρ := by
  funext p
  unfold Bindings.values Bindings.push
  cases b p <;> rfl

theorem denotes {r : Ren Γ Δ} {b : Bindings Δ} {t : Term (source F) Γ a} {u : Term F Δ a}
    (hm : M.reduct ops = Data.model) (h : Translates ops rs r b t u) (ρ : Env δ Δ) :
    Denotes M rs δ (b.values ρ) t (r.pull ρ) (u.eval M δ ρ) := by
  induction h with
  | var r b i => exact eval_cast (r i).2 (.var (r i).1) ρ
  | bool => rfl
  | global r b c σ xs hs =>
    refine ⟨fun i => (xs i).eval M δ ρ, ?_, eval_lower hm c σ xs ρ⟩
    intro i
    obtain ⟨p, hp, hb⟩ := hs i
    exact ⟨p, hp, by rw [← values_env (M := M)]; exact interpret hb ρ⟩
  | @lam _ _ _ _ _ r b dom _ _ _ ih =>
    intro x
    have he : (r.push dom).pull (ρ.push x) = (r.pull ρ).push x := by
      funext i
      cases i using Fin.cases <;> rfl
    simpa only [values_push, he, Term.eval] using ih (ρ.push x)
  | app _ _ hf hx => exact ⟨_, _, hf ρ, hx ρ, rfl⟩

theorem unique {dicts : Values T δ} {t : Term (source F) Γ a} {ρ : Env δ Γ} {x y : Val δ a}
    (hx : Denotes M rs δ dicts t ρ x) (hy : Denotes M rs δ dicts t ρ y) : x = y := by
  induction t with
  | bool | var => exact hx.trans hy.symm
  | global ref =>
    obtain ⟨_, c, σ⟩ := ref
    obtain ⟨xs, hs, rfl⟩ := hx
    obtain ⟨ys, ht, rfl⟩ := hy
    apply congrArg (Symbol.meaning M δ c σ)
    funext i
    obtain ⟨p, hp, h₁⟩ := hs i
    obtain ⟨q, hq, h₂⟩ := ht i
    rw [hp.unique hq] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  | lam _ ih => exact funext fun v => ih (hx v) (hy v)
  | app _ _ hf ha =>
    obtain ⟨f, a, h₁, h₂, rfl⟩ := hx
    obtain ⟨g, b, h₃, h₄, rfl⟩ := hy
    rw [hf h₁ h₃, ha h₂ h₄]

theorem retain {r : Ren Γ Δ} {b : Bindings Δ} {t : Term (source F) Γ a} {u : Term F Δ a}
    {ts : List (Entry F)} (h : Translates ops rs r b t u) (hs : Retains rs ts t) :
    Translates ops ts r b t u := by
  induction h with
  | var r b i => exact .var r b i
  | bool r b v => exact .bool r b v
  | global r b c σ xs he =>
    refine .global r b c σ xs fun i => ?_
    obtain ⟨p, hp, hb⟩ := he i
    exact ⟨p, hs i p hp, hb⟩
  | lam _ ih => exact .lam (ih hs)
  | app _ _ hf hx => exact .app (hf hs.1) (hx hs.2)

theorem retains_refl {t : Term (source F) Γ a} : Retains rs rs t := by
  induction t with
  | var | bool => trivial
  | global ref => cases ref; exact fun _ _ h => h
  | lam _ ih => exact ih
  | app _ _ hf hx => exact ⟨hf, hx⟩

section
variable {G : Fragment} (f : Hom F G) (N : Model G) {g : Goal n} {dicts : Values T δ}

private theorem build_map {g : Goal n} {p : Evidence F g} {b : Bindings Γ} {u : Term F Γ g.dict}
    (h : Builds b.env p u) : ∃ v, Builds b.env (p.map f) v := by
  induction h with
  | need q ok =>
    obtain ⟨i, hi, _⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨_, .need q (Option.map_eq_some_iff.mpr ⟨i, hi, rfl⟩)⟩
  | use r σ eq cs xs _ ih =>
    choose ys hy using ih
    exact ⟨_, .use (r.map f) σ eq _ ys hy⟩

theorem reinsert {ts : List (Entry G)} (ops' : Hom Data.fragment G) {r : Ren Γ Δ} {b : Bindings Δ} {t : Term (source F) Γ a} {u : Term F Δ a}
    (h : Translates ops rs r b t u)
    (hs : Retains (rs.map (Entry.map f)) ts (t.map (Symbol.map f))) :
    ∃ v, Translates ops' ts r b (t.map (Symbol.map f)) v := by
  induction h with
  | var r b i => exact ⟨_, .var r b i⟩
  | bool r b v => exact ⟨_, .bool r b v⟩
  | lam _ ih =>
    obtain ⟨v, hv⟩ := ih hs
    exact ⟨.lam v, .lam hv⟩
  | app _ _ hf hx =>
    obtain ⟨u, hu⟩ := hf hs.1
    obtain ⟨x, ha⟩ := hx hs.2
    exact ⟨.app u x, .app hu ha⟩
  | global r b c σ xs h =>
    choose ps hp hb using h
    have args := fun i => build_map f (hb i)
    choose ys hy using args
    cases c <;> refine ⟨_, .global r b _ σ ys ?_⟩ <;> intro i
    all_goals exact ⟨(ps i).map f, hs i _ (Selected.map f (hp i)), hy i⟩

theorem interpret_map (p : Evidence F g) :
    (p.map f).interpret N δ dicts = p.interpret (N.reduct f) δ dicts := by
  induction p with
  | need => rfl
  | use r σ eq xs ih =>
    simp only [Evidence.map, Evidence.interpret]
    erw [funext ih]
    rfl

theorem denotes_map {ts : List (Entry G)} {d} {Γ : Ctx n d} {a} {t : Term (source F) Γ a}
    {ρ : Env δ Γ} {v : Val δ a}
    (h : Denotes (N.reduct f) rs δ dicts t ρ v)
    (hs : Retains (rs.map (Entry.map f)) ts (t.map (Symbol.map f))) :
    Denotes N ts δ dicts (t.map (Symbol.map f)) ρ v := by
  induction t with
  | var | bool => exact h
  | lam _ ih => exact fun x => ih (h x) hs
  | app _ _ hf hx =>
    obtain ⟨u, x, hu, harg, eq⟩ := h
    exact ⟨u, x, hf hu hs.1, hx harg hs.2, eq⟩
  | global ref =>
    obtain ⟨_, c, σ⟩ := ref
    obtain ⟨xs, he, eq⟩ := h
    cases c <;> refine ⟨xs, ?_, eq⟩ <;> intro i
    all_goals
      obtain ⟨p, hp, hv⟩ := he i
      exact ⟨p.map f, hs i _ (Selected.map f hp), (interpret_map f N p).trans hv⟩

end

variable {B : Backend F} {q : Qualified} {e : Inference.Expr (source F) 0}

private theorem body {a : Ty q.plain.arity} {u : Term F q.ctx a} (h : BodyOf B q e u)
    (hm : M.reduct B.data = Data.model) :
    ∃ t : Term (source F) Fin.elim0 a, Inference.forget t.erase = e ∧
      ∀ (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)),
        Denotes M B.instances δ (q.arguments ds) t (fun i => i.elim0)
          (u.eval M δ (extend (fun i => i.elim0) ds)) := by
  obtain ⟨t, he, hu⟩ := h
  refine ⟨t, he, fun δ ds => ?_⟩
  let ρ : Env δ q.ctx := extend (fun i => i.elim0) ds
  have he : (outer Fin.elim0 (q.domains Ty.param)).pull ρ = (fun i => i.elim0) :=
    funext fun i => i.elim0
  have hv := denotes hm hu ρ
  rw [he] at hv
  exact hv

theorem implements {v : Body F q.lower} (h : Implements B q e v) (hm : M.reduct B.data = Data.model) :
    ∃ t : Body (source F) q.plain, Inference.forget t.erase = e ∧
      ∀ (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)),
        Denotes M B.instances δ (q.arguments ds) t (fun i => i.elim0)
          (Curried.uncurry δ (q.domains Ty.param) q.plain.body (v.value M δ) ds) := by
  obtain ⟨_, u, hu, rfl⟩ := h
  obtain ⟨t, he, ht⟩ := body hu hm
  refine ⟨t, he, fun δ ds => ?_⟩
  erw [Term.value, eval_abstractArgs]
  exact ht δ ds

theorem instance_denotes {r : Profile} {es : r.cls.Field → Inference.Expr (source F) 0}
    {v : Body F r.builder.lower} (h : ImplementsInstance B r es v)
    (hm : M.reduct B.data = Data.model) (i : r.cls.Field) :
    ∃ t : Term (source F) Fin.elim0 (r.cls.field r.spec.plain.body i), Inference.forget t.erase = es i ∧
      ∀ (δ : TyEnv r.spec.plain.arity) (ds : Env δ (r.spec.domains Ty.param)),
        Denotes M B.instances δ (r.spec.arguments ds) t (fun j => j.elim0)
          (Dictionary.get δ (Curried.uncurry δ (r.spec.domains Ty.param) (r.cls.dict r.spec.plain.body)
            (v.value M δ) ds) i) := by
  obtain ⟨xs, hs, hv⟩ := h.eval M hm
  obtain ⟨t, he, ht⟩ := body (hs i) hm
  refine ⟨t, he, fun δ ds => ?_⟩
  rw [hv δ ds i]
  exact ht δ ds

end Silmaril.Logic.Lem.Classes.Proofs
