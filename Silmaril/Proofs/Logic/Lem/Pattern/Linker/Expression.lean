module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Proofs

open Core Elaboration

variable {w : World} {ns : Namespace} {ps : List String} {l : Locals ps.length}
  {a r : Ty ps.length} (go : Recur w ns ps)

private theorem expect_checked {rhs : Surface.Expr} {t : Term w.frag l.ctx r}
    (h : Expression.expect (lower go) r l rhs = .ok t) :
    Justified w ns (child (ps := ps) l rhs t) := by
  unfold Expression.expect lower at h
  cases hr : recur go l rhs (some r) with
  | error => rw [hr] at h; cases h
  | ok v =>
    obtain ⟨⟨b, u⟩, hu⟩ := v
    rw [hr] at h
    change (if h : b = r then Except.ok (h ▸ u) else Elaboration.reject _ _) = Except.ok t at h
    split at h
    · subst b; cases h; exact hu
    · cases h

theorem resolved_checkedWith (choose : Surface.Pattern → Recur w ns ps) {O : @Observations w.types} {R : @Resolver w.types O _ w.runtime ps.length}
    {rows : Expression.Rows} {cs : List (@Clause w.types O _ _ w.runtime l a r)}
    (hr : letI := w.types; letI := O; R.armsWith l a r (fun p => Expression.expect (lower (choose p)) r) rows = .ok cs) :
    ∀ c ∈ bodies rows cs, Justified w ns c := by
  let _ := w.types
  intro b hb
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
  rw [bodies, List.getElem?_zipWith] at hi
  cases hc : cs[i]? with
  | none => simp [hc] at hi
  | some c =>
    obtain ⟨src, rhs, he, _, ht⟩ := (Resolver.armsWith_spec hr).2 i c hc
    rw [he, hc] at hi; cases hi
    exact expect_checked (choose src) ht

theorem outward_app {b : Ty ps.length} {F : Fragment} {ls Γ} (s : SameScope l ls Γ)
    (f : Term F l.ctx (.arr b a)) (x : Term F l.ctx b) :
    s.outward (.app f x) = .app (s.outward f) (s.outward x) :=
  let castApp (v : Telescope ps.length) (h : (⟨_, l.ctx⟩ : Telescope ps.length) = v) :
    cast (congrArg (fun z : Telescope _ => Term F z.2 a) h) (Term.app f x) =
      .app (cast (congrArg (fun z : Telescope _ => Term F z.2 (.arr b a)) h) f)
           (cast (congrArg (fun z : Telescope _ => Term F z.2 b) h) x) := by cases h; rfl
  castApp _ s.types

theorem spine_sound {α : Type} (elem : α → Bits) (xs : List α) :
    (listSpine xs.length).accepts (Bits.list elem xs) := by
  induction xs with
  | nil => intro t h; cases List.mem_singleton.mp h; rfl
  | cons x xs ih =>
    intro t h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      exact ih b hb

theorem list_matches {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
    (p : Pat M (.list a)) (u : Term F l.ctx (.list a))
    {k : Nat} {tests : Cube} (length : HasLength M u k)
    (cube : p.cube = some tests) (spine : tests ⊆ listSpine k) (δ : TyEnv ps.length) (ρ : Env δ l.ctx) :
    ∃ σ, p.Matches δ (u.eval M δ ρ) l ρ σ := by
  have h := spine_sound (observe δ a) (u.eval M δ ρ)
  rw [length δ ρ] at h
  exact p.cube_sound cube δ (u.eval M δ ρ) ρ (fun t ht => h t (spine ht))

theorem list_hit {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
    (R : Resolver M ps.length) (c : Clause M l (.list a) r) (u : Term F l.ctx (.list a))
    {k : Nat} {tests : Cube} (length : HasLength M u k)
    (cube : c.pat.cube = some tests) (spine : tests ⊆ listSpine k) (δ : TyEnv ps.length) (ρ : Env δ l.ctx) :
    (c.pat.test R.data u).eval M δ ρ = true ∧
      First δ ρ (u.eval M δ ρ) [c] 0 ((c.pat.feed u (c.pat.close l c.body)).eval M δ ρ) := by
  obtain ⟨σ, m⟩ := list_matches c.pat u length cube spine δ ρ
  exact ⟨(c.pat.test_iff R.data δ u ρ ρ).mpr ⟨σ, m⟩,
    (c.pat.eval_feed δ u c.body ρ σ m).symm ▸ .hit m⟩

theorem unary_hit {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
    {b : Ty ps.length} (R : Resolver M ps.length) {make : Closed F (.arr b a)}
    (view : View M (.ctor make)) (pat : Pat M b) (lin : (Pat.via view pat).Linear)
    (body : Term F (pat.scope l).ctx r) (fn : Term F l.ctx (.arr b a)) (y : Term F l.ctx b)
    (law : ∀ δ ρ, fn.eval M δ ρ = make.value M δ) (hit : pat.irrefutable = true)
    (δ : TyEnv ps.length) (ρ : Env δ l.ctx) :
    ((Pat.via view pat).test R.data (.app fn y)).eval M δ ρ = true ∧
      First δ ρ ((Term.app fn y).eval M δ ρ) [⟨.via view pat, lin, body⟩]
        0 ((pat.feed y (pat.close l body)).eval M δ ρ) := by
  obtain ⟨σ, h⟩ := pat.matches_of_irrefutable δ (y.eval M δ ρ) ρ hit
  have matched : (Pat.via view pat).Matches δ ((Term.app fn y).eval M δ ρ) l ρ σ :=
    ⟨_, congrFun (law δ ρ) _, h⟩
  exact ⟨((Pat.via view pat).test_iff R.data δ _ ρ ρ).mpr ⟨σ, matched⟩,
    (pat.eval_feed δ y body ρ σ h).symm ▸ .hit matched⟩

end Silmaril.Logic.Lem.Pattern.Linker.Proofs
