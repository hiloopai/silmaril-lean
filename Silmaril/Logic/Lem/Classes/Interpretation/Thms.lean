module

public import Silmaril.Logic.Lem.Classes.Interpretation.Defs
public import Silmaril.Logic.Lem.Classes.Passing.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Interpretation.Eval

public section
namespace Silmaril.Logic.Lem.Classes
open Core Indreln.Binders

variable {T : TypeModel} {F : Fragment} {n d k : Nat} {M : Model F} {δ : TyEnv n}
  {Γ : Ctx n d} {Δ : Ctx n k} {a : Ty n} {rs : List (Entry F)} {ops : Hom Data.fragment F}

theorem Qualified.eval_invoke (q : Qualified) (c : F.Const q.lower) (σ : Fin q.plain.arity → Ty n)
    (ds : ∀ i, Term F Γ (q.domains σ i)) (ρ : Env δ Γ) :
    (q.apply c σ ds).eval M δ ρ = q.invoke M δ c σ (fun i => (ds i).eval M δ ρ) :=
  Proofs.eval_invoke q c σ ds ρ

theorem Builds.interpret {g : Goal n} {p : Evidence F g} {t : Term F Γ g.dict} {env : Given F Γ}
    (h : Builds env p t) (ρ : Env δ Γ) :
    p.interpret M δ (fun q => (env q).map fun u => u.eval M δ ρ) = some (t.eval M δ ρ) :=
  Proofs.interpret h ρ

/-- Determinacy is relative to one model, table, dictionary assignment
and typed source term. No instance laws are required. -/
theorem Denotes.unique {dicts : Values T δ} {t : Term (source F) Γ a} {ρ : Env δ Γ} {x y : Val δ a}
    (hx : Denotes M rs δ dicts t ρ x) (hy : Denotes M rs δ dicts t ρ y) : x = y :=
  Proofs.unique hx hy

/-- Every translated term computes the unique value specified by the
source semantics, under the given local variable and dictionary bindings. -/
theorem Translates.eval_iff {r : Ren Γ Δ} {b : Bindings Δ} {t : Term (source F) Γ a} {u : Term F Δ a}
    (h : Translates ops rs r b t u) (hm : M.reduct ops = Data.model) (ρ : Env δ Δ) (v : Val δ a) :
    Denotes M rs δ (b.values ρ) t (r.pull ρ) v ↔ v = u.eval M δ ρ := by
  have hd := Proofs.denotes hm h ρ
  exact ⟨fun h' => h'.unique hd, fun he => he.symm ▸ hd⟩

theorem Translates.retained {r : Ren Γ Δ} {b : Bindings Δ} {t : Term (source F) Γ a}
    {u : Term F Δ a} {ts : List (Entry F)} (h : Translates ops rs r b t u)
    (hs : Retains rs ts t) : Translates ops ts r b t u :=
  Proofs.retain h hs

/-- Two insertions into the same resolved body agree when every
previously selected tree at a use site remains selected. -/
theorem Translates.agree {r : Ren Γ Δ} {b : Bindings Δ} {t : Term (source F) Γ a}
    {u v : Term F Δ a} {ts : List (Entry F)} (h : Translates ops rs r b t u)
    (hv : Translates ops ts r b t v) (hs : Retains rs ts t)
    (hm : M.reduct ops = Data.model) (ρ : Env δ Δ) : u.eval M δ ρ = v.eval M δ ρ :=
  (hv.eval_iff hm ρ _).mp (((h.retained hs).eval_iff hm ρ _).mpr rfl)

variable {B : Backend F} {q : Qualified} {e : Inference.Expr (source F) 0}

theorem Implements.denotes {v : Body F q.lower} (h : Implements B q e v) (hm : M.reduct B.data = Data.model) :
    ∃ t : Body (source F) q.plain, Inference.forget t.erase = e ∧
      ∀ (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)),
        Denotes M B.instances δ (q.arguments ds) t (fun i => i.elim0)
          (Curried.uncurry δ (q.domains Ty.param) q.plain.body (v.value M δ) ds) :=
  Proofs.implements h hm

theorem ImplementsInstance.denotes {r : Profile} {es : r.cls.Field → Inference.Expr (source F) 0}
    {v : Body F r.builder.lower} (h : ImplementsInstance B r es v)
    (hm : M.reduct B.data = Data.model) (i : r.cls.Field) :
    ∃ t : Term (source F) Fin.elim0 (r.cls.field r.spec.plain.body i), Inference.forget t.erase = es i ∧
      ∀ (δ : TyEnv r.spec.plain.arity) (ds : Env δ (r.spec.domains Ty.param)),
        Denotes M B.instances δ (r.spec.arguments ds) t (fun j => j.elim0)
          (Dictionary.get δ (Curried.uncurry δ (r.spec.domains Ty.param) (r.cls.dict r.spec.plain.body)
            (v.value M δ) ds) i) :=
  Proofs.instance_denotes h hm i

end Silmaril.Logic.Lem.Classes
