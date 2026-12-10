module

public import Silmaril.Logic.Lem.Classes.Adapter.Coverage
import Silmaril.Logic.Lem.Classes.Grouping.Thms
import Silmaril.Logic.Lem.Classes.Interpretation.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs
open Core

variable {T : TypeModel} {F : Fragment} {s : Scheme} {n d : Nat} {Γ : Ctx n d}

theorem argument_eval {env : Given F Γ} {rs args} {u : Symbol F s} {σ : Fin s.arity → Ty n}
    {i t} (h : Argument env rs args u σ i t) (M : @Model T F) (δ : TyEnv n) (ρ : Env δ Γ) (x) :
    ArgumentValue M δ ρ env rs args u σ i x ↔ x = t.eval M δ ρ := by
  obtain ⟨a, ha, e, he, hb⟩ := h
  have value := hb.interpret (M := M) ρ
  constructor
  · rintro ⟨a', ha', e', he', hv⟩
    cases ha.unique ha'
    cases he.unique he'
    exact Option.some.inj (hv.symm.trans value)
  · rintro rfl
    exact ⟨a, ha, e, he, value⟩

private theorem formals_unique {n ps} {a b c : Ty n} (h : Formals ps a b)
    (j : Formals ps a c) : b = c := by
  induction h generalizing c <;> cases j <;> first | rfl | contradiction | congr 1; apply_assumption; assumption

theorem scheme_unique {ctx ns k s} {x y : Elaboration.Shape.Scheme s}
    (h : SchemeAt ctx ns k x) (j : SchemeAt ctx ns k y) : x = y := by
  by_cases hc : TupleShape.clear s.body
  · exact (x.eq_of_clear hc).trans (y.eq_of_clear hc).symm
  rcases h with h | ⟨h, h' | ⟨_, _, hs, _, _, a⟩⟩
  · rcases j with j | ⟨j, _⟩
    · simpa using h.symm.trans j
    · simp [j] at h
  · contradiction
  · rcases j with j | ⟨_, j' | ⟨_, _, js, _, _, b⟩⟩
    · simp [h] at j
    · contradiction
    · cases Option.some.inj (hs.symm.trans js)
      exact Subtype.ext (formals_unique a b)

theorem selected_tree {ctx : Context} {ns : Elaboration.Namespace} {name : Elaboration.Key}
    {n d} {Γ : Ctx n d} {s : Scheme} {env : Given F Γ} {rs : List (Entry F)}
    {body : Elaboration.Shape.Scheme s} {σ : Fin s.arity → Ty n} {ds b expected}
    (declared : SchemeAt ctx ns name body)
    (inst : Elaboration.Shape.Specialization body σ ds b expected)
    (r : Requirement s.arity) {t} (h : ChosenAt env rs (r.at σ) (inst.args r.param) t) :
    ∃ p : Evidence F (r.at σ), Builds env p t ∧
      ∀ (other : Elaboration.Shape.Scheme s) τ a, SchemeAt ctx ns name other →
        Elaboration.Shape.Fits other.val ds (expected.map Subtype.val) τ a →
        ∀ q : Evidence F (r.at σ), Grouping.Choice rs (τ r.param) q ↔ q = p := by
  obtain ⟨p, chosen, built⟩ := h
  refine ⟨p, built, ?_⟩
  intro other τ a origin fit q
  cases scheme_unique declared origin
  rw [inst.determined τ a fit]
  exact ⟨fun hq => hq.unique chosen, fun eq => eq ▸ chosen⟩

theorem chosen_eval {env : Given F Γ} {rs g k t} (h : ChosenAt env rs g k t)
    (M : @Model T F) (δ : TyEnv n) (ρ : Env δ Γ) (x) :
    ValueAt M δ ρ env rs g k x ↔ x = t.eval M δ ρ := by
  obtain ⟨e, chose, hb⟩ := h
  have value := hb.interpret (M := M) ρ
  constructor
  · rintro ⟨p, hp, hv⟩
    cases chose.unique hp
    exact Option.some.inj (hv.symm.trans value)
  · rintro rfl
    exact ⟨e, chose, value⟩

variable {w : Elaboration.World} {ps ls : List String} {Γ : Ctx ps.length ls.length}

private theorem applied {a b} {f : Term F Γ a} {v : Term F Γ b} {xs cs}
    (h : Applied ls Γ f xs v cs) (M : @Model T F) (δ : TyEnv ps.length) (ρ : Env δ Γ) :
    AppliedValue M δ ρ a (f.eval M δ ρ) xs cs b (v.eval M δ ρ) := by
  induction h with
  | nil => exact .nil _
  | cons _ ih => exact .cons ih

theorem application {ctx ns e cs a} {t : Term w.frag Γ a} (h : Application w ctx ns ps ls Γ e t cs)
    (enabled : w.rules.isSome) (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types; ApplicationValue w ctx ns ps ls Γ e cs δ ρ a (t.eval w.runtime δ ρ) := by
  let _ := w.types
  cases h with
  | intro u σ ts origin free name found installed chosen operands =>
    refine ⟨_, _, _, _, u, σ, _, fun i => (ts i).eval w.runtime δ ρ,
      origin, free, name, found, installed, fun i x => argument_eval (chosen i) _ _ ρ x, ?_⟩
    rw [← Symbol.eval_lower (w.dataLaw enabled) u σ ts ρ]
    exact applied operands _ _ ρ

theorem keyed {ctx ns R locals e cs a key} {t : Term w.frag Γ a}
    (h : KeyedApplication w ctx ns ps ls Γ R locals e key t cs)
    (enabled : w.rules.isSome) (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    KeyedValue w ctx ns ps ls Γ R locals e cs δ ρ key (t.eval w.runtime δ ρ) := by
  let _ := w.types
  cases h with
  | intro u σ body inst ts origin free name found declared installed seen chosen operands =>
    refine ⟨_, _, _, _, u, σ, _, body, _, inst, fun i => (ts i).eval w.runtime δ ρ,
      origin, free, name, found, declared, installed, seen, rfl, fun i x => chosen_eval (chosen i) _ _ ρ x, ?_⟩
    rw [← Symbol.eval_lower (w.dataLaw enabled) u σ ts ρ]
    exact applied operands _ _ ρ

end Silmaril.Logic.Lem.Classes.Adapter.Proofs
