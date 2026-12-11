module

public import Silmaril.Logic.Lem.Classes.Adapter.Coverage
public import Silmaril.Logic.Lem.Classes.Interpretation.Thms

import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Projections

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs
open Core Indreln.Binders
open Elaboration (World Namespace)

variable {w : World} {ctx : Context} {ns : Namespace}

theorem uniqueUnsigned {s info node x rhs ps q k p n}
    (h : Destination w s info node rhs (ps, q) k p (.definition k q))
    (src : binding node = some (x, rhs)) (unsigned : info.spec s (primary s x) = none)
    {σ τ : Fin q.plain.arity → Ty n} (eq : q.plain.body.subst σ = q.plain.body.subst τ) : σ = τ := by
  cases h with
  | value y _ _ _ bind _ how =>
    have name : y = x := congrArg Prod.fst (Option.some.inj (bind.symm.trans src))
    subst y
    rcases how with signed | ⟨_, _, used⟩
    · simp [unsigned] at signed
    · exact Option.some.inj (((matchArgs_eq_some_iff used σ).mpr eq).symm.trans
        ((matchArgs_eq_some_iff used τ).mpr rfl))

private theorem inserts {B : Backend w.frag} {q : Qualified} {a : Ty q.plain.arity}
    {t : Term (source w.frag) Fin.elim0 a} {u : Term w.frag q.ctx a}
    (ht : Inserts B q t u) (hm : @Model.reduct w.types _ _ B.data w.runtime = @Data.model w.types) :
    letI := w.types
    ∀ (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)),
      Denotes w.runtime B.instances δ (q.arguments ds) t (fun i => i.elim0)
        (u.eval w.runtime δ (extend (fun i => i.elim0) ds)) := by
  let _ := w.types
  intro δ ds
  let ρ : Env δ q.ctx := extend (fun i => i.elim0) ds
  have he : (outer Fin.elim0 (q.domains Ty.param)).pull ρ = (fun i => i.elim0) :=
    funext fun i => i.elim0
  have hv := (Translates.eval_iff ht.2 hm ρ _).mpr rfl
  rw [he] at hv
  exact hv

theorem defines {rhs spec out} (h : Defines w ctx ns rhs spec out) (enabled : w.rules.isSome) :
    letI := w.types
    ∃ (B : Backend w.frag) (t : Body (source w.frag) out.1.plain),
      Installed w ctx.factories B.instances ∧
      Admitted w ctx ns rhs spec B out.1 t ∧
      ∀ (δ : TyEnv out.1.plain.arity) (ds : Env δ (out.1.domains Ty.param)),
        Denotes w.runtime B.instances δ (out.1.arguments ds) t (fun i => i.elim0)
          (Curried.uncurry δ (out.1.domains Ty.param) out.1.plain.body (out.2.value w.runtime δ) ds) := by
  let _ := w.types
  obtain ⟨B, t, u, eq, hr, _, ha, ht, hu⟩ := h
  refine ⟨B, t, hr, ha, fun δ ds => ?_⟩
  erw [← hu, Term.value, eval_abstractArgs]
  exact inserts ht (eq.symm ▸ w.dataLaw enabled) δ ds

theorem constructs {v out} (h : Constructs w ctx ns v out)
    (enabled : w.rules.isSome) (i : v.profile.cls.Field) :
    letI := w.types
    let r := v.profile
    ∃ (rs : List (Entry w.frag)) (t : Term (source w.frag) Fin.elim0 (r.cls.field r.spec.plain.body i)),
      Installed w ctx.factories rs ∧
      TypedAt (ctx.fieldView w v.profile.cls i) (ctx.fieldScope ns v.profile.cls i) v.params (v.bodies i).val _ t ∧
      ∀ (δ : TyEnv r.spec.plain.arity) (ds : Env δ (r.spec.domains Ty.param)),
        Denotes w.runtime rs δ (r.spec.arguments ds) t (fun j => j.elim0)
          (Dictionary.get δ (Curried.uncurry δ (r.spec.domains Ty.param) (r.cls.dict r.spec.plain.body)
            (out.value w.runtime δ) ds) i) := by
  let _ := w.types
  obtain ⟨B, xs, eq, hr, hs, rfl⟩ := h
  obtain ⟨t, he, ht⟩ := hs i
  have hm : w.runtime.reduct B.data = Data.model := eq.symm ▸ w.dataLaw enabled
  refine ⟨B.instances, t, hr, he, fun δ ds => ?_⟩
  erw [Term.value, eval_abstractArgs, Dictionary.get_pack _ _ _ _ hm]
  exact inserts ht hm δ ds

theorem installed_empty {z : World} (k : Elaboration.Key) (r : Profile)
    (e : Elaboration.Extension (w.extend k _ (emptyBody r)) z) :
    EmptyInstalled z (D := w.types) e.types_eq k r := by
  let _ := w.types
  obtain ⟨sym, hk, he⟩ := installed _ _ _ e
  refine ⟨sym, hk, fun δ ds => ?_⟩
  erw [he δ, Term.value, emptyBody, eval_abstractArgs]
  rfl

theorem inactive_denotes {unavailable a} (h : InactiveFields w ctx ns unavailable a)
    (enabled : w.rules.isSome) (i : a.profile.cls.Field) :
    letI := w.types
    let r := a.profile
    ∃ (rs : List (Entry w.frag))
      (t : Term (source (w.frag.sum privateNames)) Fin.elim0 (r.cls.field r.spec.plain.body i)),
      Installed w ctx.factories rs ∧
      TypedAt (ctx.checkView w unavailable) (ctx.inactiveScope ns) a.params (a.bodies i).val _ t ∧
      ∀ (extra : Model privateNames) (δ : TyEnv r.spec.plain.arity) (ds : Env δ (r.spec.domains Ty.param)),
        ∃! x, Denotes (w.runtime.sum extra) (rs.map (Entry.map Hom.left)) δ (r.spec.arguments ds)
          t (fun j => j.elim0) x := by
  let _ := w.types
  obtain ⟨B, he, hr, fields⟩ := h
  obtain ⟨t, u, ht, hu⟩ := fields i
  refine ⟨B.instances, t, hr, ht, fun extra δ ds => ?_⟩
  let ρ : Env δ a.profile.spec.ctx := extend (fun j => j.elim0) ds
  have eq : (outer Fin.elim0 (a.profile.spec.domains Ty.param)).pull ρ = (fun j => j.elim0) :=
    funext fun j => j.elim0
  have law : (w.runtime.sum extra).reduct (B.map Hom.left).data = Data.model := by
    change w.runtime.reduct B.data = Data.model
    rw [he, w.dataLaw enabled]
  have hx := (Translates.eval_iff hu.2 law ρ _).mpr rfl
  rw [eq] at hx
  exact ⟨_, hx, fun _ hy => hy.unique hx⟩

theorem mixed {s d info p v note cs z} (h : Mixed w s d info p v note cs)
    (hc : ∀ c ∈ cs, Elaboration.DeclPremise.Lowered (w := w) c)
    (enabled : w.rules.isSome) (ext : Elaboration.Extension v z) :
    ∃ hd, Realizes w s d info z hd p note := by
  let _ := w.types
  cases h with
  | value u hv valid _ child =>
    obtain ⟨sym, hk, he⟩ := installed _ _ _ ext
    refine ⟨ext.types_eq, .value u sym hv valid child (hc _ (by simp)) hk ?_⟩
    intro δ ds
    erw [he δ, Term.value, eval_abstractArgs]
    rfl
  | inactive a xs children ha he _ _ ho hfields =>
    exact ⟨ext.types_eq, .inactive a xs children ha he ho
      (fun i => ⟨hfields i, hc _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩) (installed_empty _ _ ext)⟩
  | factory a xs children _ _ _ _ ho hfields =>
    obtain ⟨sym, hk, he⟩ := installed _ _ _ ext
    refine ⟨ext.types_eq, .factory a xs children sym (by assumption) ho
      (fun i => ⟨hfields i, hc _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩) hk ?_⟩
    intro r δ ds i
    erw [he δ, Term.value, eval_abstractArgs, Dictionary.get_pack _ _ _ _ (w.dataLaw enabled)]
    rfl

section
open Elaboration (Key Extension)
variable {z : World} {keys : List (Key × Profile)} {before : List (Entry w.frag)}
  {n d m : Nat} {Γ : Ctx n d} {Δ : Ctx n m} {a : Ty n}

theorem installed_map (e : Extension w z) (h : Installed w keys before) :
    Installed z keys (before.map (Entry.map e.hom)) := by
  induction h with
  | nil => exact .nil
  | cons k r hk _ ih => exact .cons k (r.map e.hom) (e.lookup hk) ih

theorem reinsert_after (e : Extension w z) (enabled : w.rules.isSome)
    (B : Backend z.frag) (data : B.data = z.data)
    (h₁ : Installed w keys before) (h₂ : Installed z keys B.instances)
    {r : Ren Γ Δ} {b : Bindings Δ} {t : Term (source w.frag) Γ a} {u : Term w.frag Δ a}
    (old : Translates w.data before r b t u) (hd : B.Decided (t.map (Symbol.map e.hom))) :
    letI := w.types
    ∃ v, B.translate r b (t.map (Symbol.map e.hom)) = some v ∧
      ∀ (δ : TyEnv n) (ρ : Env δ Δ), u.eval w.runtime δ ρ = v.eval (z.runtimeAt e.types_eq) δ ρ := by
  let _ := w.types
  have eq := table_unique (installed_map e h₁) h₂
  have hs : Retains (before.map (Entry.map e.hom)) B.instances (t.map (Symbol.map e.hom)) := by
    rw [eq]; exact Retains.refl
  obtain ⟨v, hv⟩ := B.reinsert e.hom old hs hd
  refine ⟨v, hv, fun δ ρ => ?_⟩
  have law {D : TypeModel} (hD : z.types = D) : @Model.reduct D _ _ z.data (z.runtimeAt hD) = @Data.model D := by
    cases hD
    exact z.dataLaw (by rwa [e.rules_eq])
  have h := Translates.agree_map e.hom (z.runtimeAt e.types_eq) old (B.translate_sound hv) hs
    (by rw [e.runtime_reduct]; exact w.dataLaw enabled) (by rw [data]; exact law _) ρ
  rwa [Term.eval_map, e.runtime_reduct] at h

end

theorem converted {base} {hd : w.types = Library.Scalar.types base} {lib : Library.Adapter.Imports base w hd}
    {n d k} {Γ : Ctx n d} {a : Ty n} {u : Term w.frag Γ a}
    {b : Bindings Γ} (h : Converted ctx ns lib b k u) (enabled : w.rules.isSome) :
    letI := Library.Scalar.types base
    ∃ rs, Installed w ctx.factories rs ∧ ∃ p : Evidence w.frag ⟨numeralClass, a⟩, Selected rs p ∧
      ∀ (δ : TyEnv n) (ρ : Env δ Γ), ∃ v : Val δ (numeralClass.dict a),
        p.interpret (w.runtimeAt hd) δ (fun r => (b.env r).map fun t => t.eval (w.runtimeAt hd) δ ρ) = some v ∧
        u.eval (w.runtimeAt hd) δ ρ = (Dictionary.get δ v conversion : Nat → Val δ a) k := by
  let _ := Library.Scalar.types base
  have data {D : TypeModel} (hD : w.types = D) : @Model.reduct D _ _ w.data (w.runtimeAt hD) = @Data.model D := by
    cases hD
    exact w.dataLaw enabled
  obtain ⟨_, _, rs, hr, p, dict, hp, hb, rfl⟩ := h
  refine ⟨rs, hr, p, hp, fun δ ρ => ⟨dict.eval (w.runtimeAt hd) δ ρ, hb.interpret ρ, ?_⟩⟩
  erw [Library.Adapter.eval_applyNumeral, Dictionary.project_eval _ _ _ _ (data hd)]
  rfl

end Silmaril.Logic.Lem.Classes.Adapter.Proofs
