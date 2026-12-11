module

public import Silmaril.Logic.Lem.Classes.Passing.Defs
public import Silmaril.Logic.Lem.Classes.Resolution.Thms
public import Silmaril.Logic.Lem.Classes.Dictionary.Thms
import Silmaril.Logic.Lem.Inference.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Passing.Translation
import Silmaril.Proofs.Logic.Lem.Classes.Passing.Requirements

public section
namespace Silmaril.Logic.Lem.Classes
open Core Indreln.Binders

variable {F : Fragment} {n d k : Nat} {B : Backend F} {Γ : Ctx n d} {Δ : Ctx n k} {a : Ty n}

theorem eval_abstractArgs {T : TypeModel} (M : Model F) (δ : TyEnv n) (t : Term F (under Γ Δ) a)
    (ρ : Env δ Γ) (xs : Env δ Δ) :
    Curried.uncurry δ Δ a ((abstractArgs Δ t).eval M δ ρ) xs = t.eval M δ (extend ρ xs) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => exact ih t (ρ.push (xs 0)) (Fin.tail xs)

theorem Backend.translate_sound {r : Ren Γ Δ} {b : Bindings Δ}
    {t : Term (source F) Γ a} {u : Term F Δ a} (h : B.translate r b t = some u) :
    Translates B.data B.instances r b t u := Proofs.translates h

theorem Backend.translate_iff {r : Ren Γ Δ} {b : Bindings Δ}
    {t : Term (source F) Γ a} {u : Term F Δ a} (hd : B.Decided t) :
    B.translate r b t = some u ↔ Translates B.data B.instances r b t u :=
  ⟨Proofs.translates, fun h => Proofs.complete h hd⟩

variable {q : Qualified} {e : Inference.Expr (source F) 0}

theorem Backend.check_sound {v : Body F q.lower} (h : B.check q e = some v) :
    Implements B q e v := Proofs.check_sound h

/-- Ambiguity is tested before dictionary insertion. Search need only
reach a decision on instances arising in typings of this expression. -/
theorem Backend.check_iff {v : Body F q.lower}
    (hd : ∀ t : Body (source F) q.plain, Inference.forget t.erase = e → B.Decided t) :
    B.check q e = some v ↔ Inference.Unambiguous Fin.elim0 e q.plain.body ∧ Implements B q e v :=
  Proofs.check_iff hd

theorem Backend.qualify_plain {s : Core.Scheme} {t : Body (source F) s} {v : Backend.Declaration F}
    (h : B.qualify s t = some v) : v.1.plain = s := by
  obtain ⟨ps, _, hc⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp hc
  cases Option.some.inj eq; rfl

theorem Backend.infer_sound {v : Backend.Declaration F} (h : B.infer e = some v) :
    Implements B v.1 e v.2 := (Proofs.infer_sound h).1

/-- Principality concerns only the plain scheme. Specializations can select
other dictionaries, or have unsatisfied prerequisites. -/
theorem Backend.infer_plain_principal {v : Backend.Declaration F} (h : B.infer e = some v)
    (a : Ty n) :
    (∃ t : Term (source F) Fin.elim0 a, Inference.forget t.erase = e) ↔
      ∃ σ, v.1.plain.body.subst σ = a :=
  (Proofs.infer_sound h).2 n a

/-- Successful inference has determined all the hidden type arguments. -/
theorem Backend.infer_unambiguous {v : Backend.Declaration F} (h : B.infer e = some v)
    (a : Ty n) : Inference.Unambiguous Fin.elim0 e a := by
  obtain ⟨_, ht, _⟩ := Option.bind_eq_some_iff.mp h
  exact Inference.generalize_unambiguous ht a

theorem Backend.factory_sound {p : Profile} {methods : p.cls.Field → Inference.Expr (source F) 0}
    {v : Body F p.builder.lower} (h : B.factory p methods = some v) :
    ImplementsInstance B p methods v := Proofs.factory_sound h

theorem Backend.factory_iff {p : Profile} {methods : p.cls.Field → Inference.Expr (source F) 0}
    {v : Body F p.builder.lower}
    (hd : ∀ i (t : Term (source F) Fin.elim0 (p.cls.field p.spec.plain.body i)),
      Inference.forget t.erase = methods i → B.Decided t) :
    B.factory p methods = some v ↔
      (∀ i, Inference.Unambiguous Fin.elim0 (methods i) (p.cls.field p.spec.plain.body i)) ∧
        ImplementsInstance B p methods v :=
  Proofs.factory_iff hd

/-- For these type instances and this table, the residual constraints
are exact even when the expression introduces further local binders. -/
theorem Backend.requirements_exact (t : Term (source F) Γ a) {ps : List (Requirement n)}
    (h : B.requirements t = some ps) (r : Ren Γ Δ) (b : Bindings Δ) :
    (B.translate r b t).isSome ↔ ∀ p ∈ ps, (b p).isSome :=
  Proofs.requirements_exact t h r b

/-- Successful collection has settled every search in this body. -/
theorem Backend.requirements_decided (t : Term (source F) Γ a) {ps : List (Requirement n)}
    (h : B.requirements t = some ps) : B.Decided t := Proofs.decided t h

theorem Backend.close_exact (q : Qualified) (t : Body (source F) q.plain) {ps}
    (h : B.requirements t = some ps) : (B.close q t).isSome ↔ q.Valid ∧ ps ⊆ q.needs :=
  Proofs.close_exact q t h

/-- At the inferred plain scheme each valid covering prefix admits
exactly the implementations recognized by the checker. -/
theorem Backend.infer_check_iff {v : Backend.Declaration F} (h : B.infer e = some v)
    (qs : List (Requirement v.1.plain.arity)) (u : Body F (Qualified.mk v.1.plain qs).lower) :
    B.check ⟨v.1.plain, qs⟩ e = some u ↔ Implements B ⟨v.1.plain, qs⟩ e u :=
  (Proofs.minimal h qs).1 u

/-- Necessary and sufficient constraints for any implementation at
this plain scheme and this ordered instance table. -/
theorem Backend.infer_minimal {v : Backend.Declaration F} (h : B.infer e = some v)
    (qs : List (Requirement v.1.plain.arity)) :
    (∃ u, Implements B ⟨v.1.plain, qs⟩ e u) ↔ Qualified.Valid ⟨v.1.plain, qs⟩ ∧ v.1.needs ⊆ qs := by
  simpa only [Option.isSome_iff_exists, Backend.infer_check_iff h qs] using (Proofs.minimal h qs).2

/-- Applying the checked factory to any dictionary values recovers exactly
the elaborated method values, relative to the selected implementations. -/
theorem ImplementsInstance.eval {T : TypeModel} {r : Profile}
    {es : r.cls.Field → Inference.Expr (source F) 0} {v : Body F r.builder.lower}
    (h : ImplementsInstance B r es v) (M : Model F) (hm : M.reduct B.data = Data.model) :
    ∃ xs : ∀ i, Term F r.spec.ctx (r.cls.field r.spec.plain.body i),
      (∀ i, BodyOf B r.spec (es i) (xs i)) ∧
      ∀ (δ : TyEnv r.spec.plain.arity) (ds : Env δ (r.spec.domains Ty.param)) (i : r.cls.Field),
        Dictionary.get δ
          (Curried.uncurry δ (r.spec.domains Ty.param) (r.cls.dict r.spec.plain.body)
            (v.value M δ) ds) i = (xs i).eval M δ (extend (fun j => j.elim0) ds) := by
  obtain ⟨_, xs, hs, rfl⟩ := h
  refine ⟨xs, hs, fun δ ds i => ?_⟩
  erw [Term.value, eval_abstractArgs, Dictionary.get_pack M δ _ B.data hm]; rfl

end Silmaril.Logic.Lem.Classes
