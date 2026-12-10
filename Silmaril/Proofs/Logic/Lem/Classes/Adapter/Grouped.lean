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

end Silmaril.Logic.Lem.Classes.Adapter.Proofs
