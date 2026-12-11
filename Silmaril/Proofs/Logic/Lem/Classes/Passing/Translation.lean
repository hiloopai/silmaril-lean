module

public import Silmaril.Logic.Lem.Classes.Passing.Defs
public import Silmaril.Logic.Lem.Classes.Resolution.Thms
public import Silmaril.Logic.Lem.Inference.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Proofs
open Core Indreln.Binders

variable {F : Fragment} {n d k : Nat} {B : Backend F} {Γ : Ctx n d} {Δ : Ctx n k} {a : Ty n}
  {r : Ren Γ Δ} {b : Bindings Δ} {t : Term (source F) Γ a} {u : Term F Δ a}

theorem translates (h : B.translate r b t = some u) :
    Translates B.data B.instances r b t u := by
  induction t generalizing k with
  | var i => cases h; exact .var r b i
  | bool v => cases h; exact .bool r b v
  | global ref =>
    rcases ref with ⟨s, c, σ⟩
    obtain ⟨xs, hx, eq⟩ := Option.map_eq_some_iff.mp h
    subst u
    exact .global r b c σ xs fun i => synth_sound ((collect_eq_some_iff _ _).mp hx i)
  | lam t ih =>
    simp only [Backend.translate, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact .lam (ih hx)
  | app f x hf hx =>
    simp only [Backend.translate, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v, hv, w, hw, rfl⟩ := h
    exact .app (hf hv) (hx hw)

theorem complete (h : Translates B.data B.instances r b t u) (hd : B.Decided t) :
    B.translate r b t = some u := by
  induction h with
  | var | bool => rfl
  | global r b c σ xs hp =>
    apply Option.map_eq_some_iff.mpr
    exact ⟨xs, (collect_eq_some_iff _ xs).mpr (fun i => (synth_iff (hd i)).mpr (hp i)), rfl⟩
  | lam _ ih => simp [Backend.translate, ih hd]
  | app _ _ hf hx => simp [Backend.translate, hf hd.1, hx hd.2]

variable {q : Qualified} {e : Inference.Expr (source F) 0} {v : Body F q.lower}

private theorem close_sound {t : Body (source F) q.plain}
    (he : Inference.forget t.erase = e) (h : B.close q t = some v) :
    Implements B q e v := by
  unfold Backend.close at h
  split at h
  · rename_i hv
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hv, u, ⟨t, he, translates hu⟩, rfl⟩
  · cases h

theorem check_sound (h : B.check q e = some v) : Implements B q e v := by
  obtain ⟨t, ht, hu⟩ := Option.bind_eq_some_iff.mp h
  exact close_sound ((Inference.check_eq_some_iff t).mp ht).1 hu

theorem check_iff (hd : ∀ t : Body (source F) q.plain, Inference.forget t.erase = e → B.Decided t) :
    B.check q e = some v ↔ Inference.Unambiguous Fin.elim0 e q.plain.body ∧ Implements B q e v := by
  constructor
  · intro h
    obtain ⟨t, ht, _⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨((Inference.check_eq_some_iff t).mp ht).2, check_sound h⟩
  · rintro ⟨ha, hv, u, ⟨t, he, hu⟩, rfl⟩
    apply Option.bind_eq_some_iff.mpr
    refine ⟨t, (Inference.check_eq_some_iff t).mpr ⟨he, ha⟩, ?_⟩
    simp only [Backend.close, hv, ↓reduceIte]
    exact Option.map_eq_some_iff.mpr ⟨u, complete hu (hd t he), rfl⟩

theorem infer_sound {v : Backend.Declaration F} (h : B.infer e = some v) :
    Implements B v.1 e v.2 ∧ ∀ m (a : Ty m),
      (∃ t : Term (source F) Fin.elim0 a, Inference.forget t.erase = e) ↔
        ∃ σ, v.1.plain.body.subst σ = a := by
  unfold Backend.infer Backend.qualify at h
  obtain ⟨⟨s, t⟩, ht, hu⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ps, _, hc⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨w, hw, eq⟩ := Option.bind_eq_some_iff.mp hc
  cases Option.some.inj eq
  exact ⟨close_sound (Inference.generalize_forget ht) hw,
    fun _ a => Inference.generalize_principal ht a⟩

theorem factory_sound {p : Profile} {methods : p.cls.Field → Inference.Expr (source F) 0}
    {v : Body F p.builder.lower} (h : B.factory p methods = some v) :
    ImplementsInstance B p methods v := by
  by_cases hv : p.Valid
  · simp only [Backend.factory, hv, ↓reduceIte] at h
    obtain ⟨xs, hx, eq⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨hv, xs, fun i => ?_, Option.some.inj eq⟩
    obtain ⟨t, ht, hu⟩ := Option.bind_eq_some_iff.mp ((collect_eq_some_iff _ xs).mp hx i)
    exact ⟨t, ((Inference.check_eq_some_iff t).mp ht).1, translates hu⟩
  · simp [Backend.factory, hv] at h

theorem factory_iff {p : Profile} {methods : p.cls.Field → Inference.Expr (source F) 0}
    {v : Body F p.builder.lower}
    (hd : ∀ i (t : Term (source F) Fin.elim0 (p.cls.field p.spec.plain.body i)),
      Inference.forget t.erase = methods i → B.Decided t) :
    B.factory p methods = some v ↔
      (∀ i, Inference.Unambiguous Fin.elim0 (methods i) (p.cls.field p.spec.plain.body i)) ∧
        ImplementsInstance B p methods v := by
  constructor
  · intro h
    have hs := factory_sound h
    refine ⟨fun i => ?_, hs⟩
    simp only [Backend.factory, hs.1, ↓reduceIte] at h
    obtain ⟨xs, hx, _⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, _⟩ := Option.bind_eq_some_iff.mp ((collect_eq_some_iff _ xs).mp hx i)
    exact ((Inference.check_eq_some_iff t).mp ht).2
  · rintro ⟨ha, hv, xs, hs, rfl⟩
    simp only [Backend.factory, hv, ↓reduceIte]
    refine Option.bind_eq_some_iff.mpr ⟨xs, (collect_eq_some_iff _ xs).mpr ?_, rfl⟩
    intro i
    obtain ⟨t, he, hu⟩ := hs i
    exact Option.bind_eq_some_iff.mpr
      ⟨t, (Inference.check_eq_some_iff t).mpr ⟨he, ha i⟩, complete hu (hd i t he)⟩

end Silmaril.Logic.Lem.Classes.Proofs
