module

public import Silmaril.Logic.Lem.Classes.Passing.Defs
public import Silmaril.Logic.Lem.Classes.Resolution.Thms
public import Silmaril.Logic.Lem.Inference.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Passing.Translation

/-! # The residual prefix is necessary and sufficient at fixed type instances -/

public section
namespace Silmaril.Logic.Lem.Classes.Proofs
open Core Indreln.Binders

variable {F : Fragment} {n d k : Nat} {B : Backend F} {Γ : Ctx n d} {Δ : Ctx n k} {a : Ty n}

private theorem collect_some {β : Fin k → Type} (f : ∀ i, Option (β i)) :
    (collect f).isSome ↔ ∀ i, (f i).isSome := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨xs, hx⟩ i
    simp [(collect_eq_some_iff _ _).mp hx i]
  · intro h
    exact ⟨_, (collect_eq_some_iff _ _).mpr (fun i => (Option.some_get (h i)).symm)⟩

private theorem prerequisites {g : Goal n} {ps : List (Requirement n)}
    (h : B.prerequisites g = some ps) (b : Bindings Δ) :
    (synth B.instances B.depth b.env g).isSome ↔ ∀ p ∈ ps, (b p).isSome := by
  cases hr : resolve B.instances B.depth g <;> simp [Backend.prerequisites, hr] at h
  subst ps
  simp only [synth, hr, Evidence.build_isSome, Bindings.env, Option.isSome_map]

theorem requirements_exact (t : Term (source F) Γ a) {ps : List (Requirement n)}
    (h : B.requirements t = some ps) (r : Ren Γ Δ) (b : Bindings Δ) :
    (B.translate r b t).isSome ↔ ∀ p ∈ ps, (b p).isSome := by
  induction t generalizing k ps with
  | var | bool => cases h; simp [Backend.translate]
  | global ref =>
    obtain ⟨xs, hx, he⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj he
    have hi := (collect_eq_some_iff _ xs).mp hx
    change (B.use b.env ref.sym ref.args).isSome ↔ _
    unfold Backend.use
    erw [Option.isSome_map, collect_some]
    constructor
    · intro h p hp
      obtain ⟨l, hl, hm⟩ := List.mem_flatten.mp hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact (prerequisites (hi i) b).mp (h i) p hm
    · intro h i
      apply (prerequisites (hi i) b).mpr
      exact fun p hp => h p (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hp⟩)
  | lam t ih =>
    simp only [Backend.translate, Option.isSome_map, ih h, Bindings.push]
  | app f x hf hx =>
    obtain ⟨us, hu, he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs, hv, he⟩ := Option.bind_eq_some_iff.mp he
    cases Option.some.inj he
    rw [List.forall_mem_append, ← hf hu r b, ← hx hv r b]
    cases h₁ : B.translate r b f <;> cases h₂ : B.translate r b x <;>
      simp [Backend.translate, h₁, h₂]

theorem close_exact (q : Qualified) (t : Body (source F) q.plain) {ps}
    (h : B.requirements t = some ps) : (B.close q t).isSome ↔ q.Valid ∧ ps ⊆ q.needs := by
  by_cases hv : q.Valid
  · simp only [Backend.close, Qualified.lower, hv, ↓reduceIte, true_and, Backend.body]
    erw [Option.isSome_map, requirements_exact t h]
    simp [Qualified.bindings, List.subset_def, List.idxOf_lt_length_iff]
  · simp [Backend.close, hv]

private theorem decided (t : Term (source F) Γ a) {ps} (h : B.requirements t = some ps) :
    B.Decided t := by
  induction t generalizing ps with
  | var | bool => trivial
  | global ref =>
    intro i hi
    obtain ⟨xs, hx, _⟩ := Option.bind_eq_some_iff.mp h
    have hs := (collect_eq_some_iff _ xs).mp hx i
    simp only [Backend.prerequisites, hi] at hs
    cases hs
  | lam _ ih => exact ih h
  | app _ _ hf hx =>
    obtain ⟨_, hu, he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hv, _⟩ := Option.bind_eq_some_iff.mp he
    exact ⟨hf hu, hx hv⟩

theorem minimal {e : Inference.Expr (source F) 0} {v : Backend.Declaration F}
    (h : B.infer e = some v) (qs : List (Requirement v.1.plain.arity)) :
    let q := Qualified.mk v.1.plain qs
    (∀ u, B.check q e = some u ↔ Implements B q e u) ∧
      ((B.check q e).isSome ↔ q.Valid ∧ v.1.needs ⊆ qs) := by
  unfold Backend.infer Backend.qualify at h
  obtain ⟨⟨s, t⟩, ht, hu⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ps, hp, hc⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨w, _, eq⟩ := Option.bind_eq_some_iff.mp hc
  cases Option.some.inj eq
  have he := Inference.generalize_forget ht
  have ha := Inference.generalize_unambiguous ht s.body
  have check := (Inference.check_eq_some_iff t).mpr ⟨he, ha⟩
  have hd : ∀ t' : Body (source F) s, Inference.forget t'.erase = e → B.Decided t' := by
    intro t' he'
    rw [ha t' t he' he]
    exact decided t hp
  refine ⟨fun u => (check_iff (q := ⟨s, qs⟩) (v := u) hd).trans (and_iff_right ha), ?_⟩
  simpa only [Backend.check, check, Option.bind_some, bind, List.subset_def, List.mem_eraseDups]
    using close_exact ⟨s, qs⟩ t hp

end Silmaril.Logic.Lem.Classes.Proofs
