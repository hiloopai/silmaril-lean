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

open Inference in
theorem solveArrow_types {n} {l r : Hints n} {b : Pattern n} {dom cod}
    (h : l.solveArrow r b = some (dom, cod)) :
    (∃ μ, Solves μ (l.problem r b)) ∧
    ∀ (σ : Subst (@Head.arity n)), Solves σ (l.problem r b) →
      ∀ (ρ : Nat → Ty n), Pattern.decode Ty.param ρ (l.type.subst σ) = .arr dom cod ∧
        Pattern.decode Ty.param ρ (r.type.subst σ) = dom ∧ Pattern.decode Ty.param ρ (b.subst σ) = cod := by
  unfold Hints.solveArrow at h
  obtain ⟨μ, hm, h⟩ := Option.bind_eq_some_iff.mp h
  have pr := solve_principal hm
  refine ⟨⟨μ, pr.1⟩, ?_⟩
  obtain ⟨_, hc, h⟩ := Option.bind_eq_some_iff.mp h
  have closed : (l.type.subst μ).vars = [] := by simpa using hc
  split at h <;> try contradiction
  cases h
  intro σ hs ρ
  have arrow : Pattern.decode Ty.param ρ (l.type.subst σ) = .arr dom cod := by
    rw [← pr.2 σ hs, Mono.subst_seq, Pattern.decode_subst]
    exact ((Pattern.decode_eq_iff _ _ _ (fun _ => .bool)).mpr (by simp [closed])).trans (by assumption)
  refine ⟨arrow, ?_⟩
  rw [hs (l.type, Pattern.arrow r.type b) (.head _)] at arrow
  exact Ty.arr.inj arrow

theorem mixed_children {w : Elaboration.World} {ctx : Context} {ns : Elaboration.Namespace}
    {ps ls : List String} {Γ : Ctx ps.length ls.length} {δ : Elaboration.Shape.Locals Γ}
    {fuel f x hint out} (go : Elaboration.Recur w ns ps)
    (h : mixedApp w ns ps ls Γ ctx go fuel f x hint δ = some (.ok out)) :
    ∃ (a : Ty ps.length) (fn : Elaboration.Checked w ns ps ls Γ f.val (.arr a out.1))
        (arg : Elaboration.Checked w ns ps ls Γ x.val a),
      DomainAgrees w ctx ns ps ls Γ δ f.val x.val a ∧ out.2.term = .app fn.term arg.term := by
  unfold mixedApp at h
  obtain ⟨⟨a, b⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  have hc := Option.some.inj h
  simp only [bind, Except.bind] at hc
  repeat' first | split at hc | contradiction
  cases hc
  exact ⟨a, _, _, PLift.down (by assumption), rfl⟩

theorem scheme_unique {ctx ns k s} {x y : Elaboration.Shape.Scheme s}
    (h : SchemeAt ctx ns k x) (j : SchemeAt ctx ns k y) : x = y := by
  rcases h with h | ⟨_, h⟩
  · rcases j with j | ⟨j, _⟩
    · simpa using h.symm.trans j
    · simp [j] at h
  · exact (x.eq_of_clear h).trans (y.eq_of_clear h).symm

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

section
variable {ps ls : List String} {Γ : Ctx ps.length ls.length} {locals : Elaboration.Shape.Locals Γ}
  {f x : Surface.Expr} {b : Ty ps.length}

variable {ctx : Context} {ns : Elaboration.Namespace}

theorem reference_domain (ref : KeyedReference w ctx ns ps ls Γ locals f x b)
    (τ : Fin ref.scheme.arity → Ty ps.length) :
    ref.body.val.subst τ = ref.domain.val ↔ τ = fun i => (ref.inst.args i).val := by
  constructor
  · intro h
    exact ref.inst.determined τ ref.domain.val ⟨h, by simp⟩
  · rintro rfl
    exact ref.inst.fits.1.trans (ref.inst.fits.2 _ (by simp))

theorem reference_eval (ref : KeyedReference w ctx ns ps ls Γ locals f x b)
    (head : Term w.frag Γ (.arr (ref.scheme.body.subst ref.args) b))
    (enabled : w.rules.isSome) (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    ∃ ds : Env δ (ref.symbol.signature.domains ref.args),
      (∀ i v, ValueAt w.runtime δ ρ (dictionaries ls Γ).env ref.entries (ref.symbol.signature.goals ref.args i)
        (ref.inst.args (ref.symbol.needs.get i).param) v ↔ v = ds i) ∧
      (ref.apply head).eval w.runtime δ ρ =
        head.eval w.runtime δ ρ (ref.symbol.meaning w.runtime δ ref.args ds) := by
  let _ := w.types
  refine ⟨fun i => (ref.dicts i).eval w.runtime δ ρ, fun i v => chosen_eval (ref.chosen i) _ _ ρ v, ?_⟩
  rw [← Symbol.eval_lower (w.dataLaw enabled) ref.symbol ref.args ref.dicts ρ]
  rfl

end

end Silmaril.Logic.Lem.Classes.Adapter.Proofs
