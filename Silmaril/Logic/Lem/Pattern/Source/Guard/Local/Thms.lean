module

public import Silmaril.Logic.Lem.Pattern.Source.Guard.Thms

/-! # Simultaneous local binding with arbitrary child interpretations -/

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Guard
open Core Linker Reconstruction.Expression Elaboration

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps ls : List String} {Γ : Ctx ps.length ls.length} {l : Locals ps.length}
  {a r : Ty ps.length} {R : Resolver M ps.length} {b : Surface.Binding Surface.Expr} {rhs : Surface.Expr}
  (s : SameScope l ls Γ) (A : Arms R l a [((Pattern.Expression.localBinding R b).1, rhs)])
  {δ : TyEnv ps.length}

private theorem single_hit {ρ : Env δ l.ctx} {x : Val δ a} (hit : A.Hits δ ρ x) :
    ∃ σ, A.Priority δ ρ x 0 σ := by
  obtain ⟨i,σ,h⟩ := A.hit_iff.mp hit
  have : i = 0 := Fin.eq_zero i
  subst i; exact ⟨σ,h⟩

/-- The initializer sees only the outer names. All binders enter one
environment for the body, even for a shadowing or unused name.
Both child interpretations can use other source forms. -/
theorem local_binding (children : ∀ i, Site.Value δ
    (Fin.cons (α := fun _ => Site ps) (atScope l (Pattern.Expression.localBinding R b).2 a) (A.sites r) i))
    (ρ : Env δ Γ) (hit : A.Hits δ (s.env δ ρ) (children 0 (toScope (scope l).property δ (s.env δ ρ)))) :
    let outer := s.env δ ρ
    let x := children 0 (toScope (scope l).property δ outer)
    ∃! σ, (A.pat 0).Matches δ x l outer σ ∧ (A.pat 0).Binds δ x l outer σ ∧
      meaning δ (.input s (.letIn b rhs) A) children ρ = children 1 (toScope (scope _).property δ σ) := by
  obtain ⟨σ,h⟩ := single_hit A hit
  exact ⟨σ, ⟨h.1, (A.binds h).1, input_hit s _ A children ρ h⟩,
    fun _ k => Pat.matches_unique _ _ _ _ k.1 h.1⟩

/-- Every ready strict let has that unique environment at every input.
Both the ordinary matrix and the guarded list selector are included. -/
theorem eval_local_binding {w : World} {obs : @Observations w.types}
    (R : @Resolver w.types obs _ w.runtime ps.length) (L : @Includes w.types _ _ w.runtime (@Lists.model w.types)) :
    letI := w.types
    letI := obs
    ∀ (A : Arms R l a [((Pattern.Expression.localBinding R b).1, rhs)])
      (xs : ∀ i, Site.Code w.frag
        (Fin.cons (α := fun _ => Site ps) (atScope l (Pattern.Expression.localBinding R b).2 a) (A.sites r) i)),
    strict (.input s (.letIn b rhs) A) xs → ∀ (δ : TyEnv ps.length) (ρ : Env δ Γ),
    let outer := s.env δ ρ
    let x := (xs 0).eval w.runtime δ (toScope (scope l).property δ outer)
    ∃! σ, (A.pat 0).Matches δ x l outer σ ∧ (A.pat 0).Binds δ x l outer σ ∧
      (code R L (.input s (.letIn b rhs) A) xs).eval w.runtime δ ρ =
        (xs 1).eval w.runtime δ (toScope (scope _).property δ σ) := by
  let _ := w.types
  intro A xs ok δ ρ
  rw [evaluation]
  exact local_binding s A (fun i => (xs i).eval w.runtime δ) ρ (ok δ _)

end Silmaril.Logic.Lem.Pattern.Source.Guard
