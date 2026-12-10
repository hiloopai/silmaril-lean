module

public import Silmaril.Logic.Lem.Classes.Adapter.Coverage
public import Silmaril.Logic.Lem.Classes.Interpretation.Thms

import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Projections

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs
open Core Indreln.Binders
open Elaboration (World Namespace)

variable {w : World} {ctx : Context} {ns : Namespace}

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
  have hv := (Translates.eval_iff ht hm ρ _).mpr rfl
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
  | factory a xs children _ _ _ ho hfields =>
    obtain ⟨sym, hk, he⟩ := installed _ _ _ ext
    refine ⟨ext.types_eq, .factory a xs children sym (by assumption) ho
      (fun i => ⟨hfields i, hc _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩) hk ?_⟩
    intro r δ ds i
    erw [he δ, Term.value, eval_abstractArgs, Dictionary.get_pack _ _ _ _ (w.dataLaw enabled)]
    rfl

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
