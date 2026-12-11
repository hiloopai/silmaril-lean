module

public import Silmaril.Logic.Lem.Classes.Interpretation.Defs
public import Silmaril.Logic.Lem.Classes.Passing.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Interpretation.Eval

public section
namespace Silmaril.Logic.Lem.Classes
open Core Indreln.Binders

variable {T : TypeModel} {F : Fragment} {n d k : Nat} {M : Model F} {δ : TyEnv n}
  {Γ : Ctx n d} {Δ : Ctx n k} {a : Ty n} {rs : List (Entry F)} {ops : Hom Data.fragment F}

/-- Local dictionary lookup reads the exact slots of the open environment. -/
theorem Bindings.eval_env (b : Bindings Γ) (ρ : Env δ Γ) :
    (fun p => (b.env p).map fun t => t.eval M δ ρ) = b.values ρ :=
  Proofs.values_env (M := M) b ρ

theorem Bindings.values_rename (b : Bindings Γ) (r : Ren Γ Δ) (ρ : Env δ Δ) :
    (b.rename r).values ρ = b.values (r.pull ρ) :=
  Proofs.values_rename b r ρ

theorem Bindings.values_push (b : Bindings Γ) (ρ : Env δ Γ) (x : Val δ a) :
    (b.push a).values (ρ.push x) = b.values ρ :=
  Proofs.values_push b ρ x

theorem Qualified.eval_invoke (q : Qualified) (c : F.Const q.lower) (σ : Fin q.plain.arity → Ty n)
    (ds : ∀ i, Term F Γ (q.domains σ i)) (ρ : Env δ Γ) :
    (q.apply c σ ds).eval M δ ρ = q.invoke M δ c σ (fun i => (ds i).eval M δ ρ) :=
  Proofs.eval_invoke q c σ ds ρ

theorem Symbol.eval_lower {s : Core.Scheme} (hm : M.reduct ops = Data.model) (c : Symbol F s)
    (σ : Fin s.arity → Ty n) (ds : ∀ i, Term F Γ (c.signature.domains σ i)) (ρ : Env δ Γ) :
    (c.lower ops σ ds).eval M δ ρ = c.meaning M δ σ (fun i => (ds i).eval M δ ρ) :=
  Proofs.eval_lower hm c σ ds ρ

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

theorem Retains.refl {t : Term (source F) Γ a} : Retains rs rs t := Proofs.retains_refl

theorem Evidence.interpret_map {G : Fragment} (f : Hom F G) (N : Model G) {dicts : Values T δ}
    {g : Goal n} (p : Evidence F g) :
    (p.map f).interpret N δ dicts = p.interpret (N.reduct f) δ dicts :=
  Proofs.interpret_map f N p

/-- A typed source expression can be transported to an extended signature
and reinterpreted under a new table if its specialized choices survive. -/
theorem Denotes.transport {G : Fragment} (f : Hom F G) (N : Model G) {dicts : Values T δ}
    {ts : List (Entry G)} {t : Term (source F) Γ a} {ρ : Env δ Γ} {v : Val δ a}
    (h : Denotes (N.reduct f) rs δ dicts t ρ v)
    (hs : Retains (rs.map (Entry.map f)) ts (t.map (Symbol.map f))) :
    Denotes N ts δ dicts (t.map (Symbol.map f)) ρ v :=
  Proofs.denotes_map f N h hs

theorem Translates.agree_map {G : Fragment} (f : Hom F G) (N : Model G) {ops' : Hom Data.fragment G}
    {r : Ren Γ Δ} {b : Bindings Δ} {t : Term (source F) Γ a} {u : Term F Δ a} {v : Term G Δ a}
    {ts : List (Entry G)} (h : Translates ops rs r b t u)
    (hv : Translates ops' ts r b (t.map (Symbol.map f)) v)
    (hs : Retains (rs.map (Entry.map f)) ts (t.map (Symbol.map f)))
    (hm : (N.reduct f).reduct ops = Data.model) (hn : N.reduct ops' = Data.model) (ρ : Env δ Δ) :
    (u.map f).eval N δ ρ = v.eval N δ ρ := by
  rw [Term.eval_map]
  exact (hv.eval_iff hn ρ _).mp (Denotes.transport f N ((h.eval_iff hm ρ _).mpr rfl) hs)

/-- Run insertion again in a larger signature. The budget need only
decide the specialized constraints appearing in the transported term. -/
theorem Backend.reinsert {G : Fragment} (B : Backend G) (f : Hom F G)
    {r : Ren Γ Δ} {b : Bindings Δ} {t : Term (source F) Γ a} {u : Term F Δ a}
    (h : Translates ops rs r b t u)
    (hs : Retains (rs.map (Entry.map f)) B.instances (t.map (Symbol.map f)))
    (hd : B.Decided (t.map (Symbol.map f))) :
    ∃ v, B.translate r b (t.map (Symbol.map f)) = some v := by
  obtain ⟨v, hv⟩ := Proofs.reinsert f B.data h hs
  exact ⟨v, (B.translate_iff hd).mpr hv⟩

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
