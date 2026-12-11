module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Inline
import Silmaril.Proofs.Logic.Lem.Numeric.Vector.Church.Inline

/-! # Whole-term preservation for selector substitution -/

public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church
open Core (Term TypeModel TyEnv Ctx Fragment Model Val Hom Ref)

variable {n d : Nat} {F G H : Fragment} {T U : TypeModel}
  {M : @Model (types T) F} {N : @Model U G} {f : Inline F G}
  {Γ Δ : Ctx n d} {a : Core.Ty n}

theorem vectors_sound (T U : TypeModel) : vectors.Sound (model T) (noGlobals U) :=
  Proofs.vectors_sound T U

theorem data_sound (T U : TypeModel) : data.Sound (@Core.Data.model (types T)) (@Core.Data.model U) :=
  Proofs.data_sound T U

theorem Inline.Sound.sum {L : @Model (types T) H} {g : Inline H G}
    (hf : f.Sound M N) (hg : g.Sound L N) : Inline.Sound (f.sum g) (@Model.sum (types T) _ _ M L) N := by
  rintro n δ ⟨s, c | c, ts⟩
  · exact hf δ ⟨s, c, ts⟩
  · exact hg δ ⟨s, c, ts⟩

theorem Inline.Sound.map {P : @Model U H} (hf : f.Sound M N) (g : Hom G H)
    (kept : @Model.reduct U _ _ g P = N) : Inline.Sound (f.map g) M P := by
  intro n δ r
  simp only [Inline.map, Term.value, Term.eval_map, kept]
  exact hf δ r

theorem Inline.Sound.withVectors (hf : f.Sound M N) :
    Inline.Sound f.withVectors (@Model.sum (types T) _ _ M (model T)) N := by
  exact hf.sum (Inline.Sound.map (vectors_sound T U) fromPure (by funext s c; exact nomatch c))

/-- Each use must be justified in this assignment. No replacements
or agreement equations for unused global symbols are required. -/
theorem Inline.eval_onTerm (δ : TyEnv n) (t : Term F Γ a) (code : Inline.On G (Lem.ToHOL.refs t))
    (sound : code.Sound M N δ) {h : Aligned Γ Δ}
    {ρ : @Core.Env _ _ (types T) δ Γ} {σ : @Core.Env _ _ U δ Δ} (env : EnvRel δ h ρ σ) :
    (relation T U δ a).rel (@Term.eval _ (types T) _ M δ _ _ _ t ρ)
      (@Term.eval _ U _ N δ _ _ _ (Inline.onTerm h t code) σ) :=
  Proofs.eval_onTerm δ t code sound env

theorem Inline.Sound.eval_term (hf : f.Sound M N) (δ : TyEnv n) (t : Term F Γ a)
    {h : Aligned Γ Δ} {ρ : @Core.Env _ _ (types T) δ Γ} {σ : @Core.Env _ _ U δ Δ}
    (env : EnvRel δ h ρ σ) :
    (relation T U δ a).rel (@Term.eval _ (types T) _ M δ _ _ _ t ρ)
      (@Term.eval _ U _ N δ _ _ _ (f.term h t) σ) :=
  Inline.eval_onTerm δ t _ (fun r _ => hf δ r) env

theorem Inline.Sound.value (hf : f.Sound M N) (δ : TyEnv n) (t : Term F Fin.elim0 a) :
    (relation T U δ a).rel (@Term.value _ (types T) _ _ M t δ)
      (@Term.value _ U _ _ N (f.closed t) δ) :=
  hf.eval_term δ t (fun i => i.elim0)

/-- Readback is a left inverse on the full native carrier. No
surjectivity premise on selector functions is needed. -/
theorem Readback.read_put {α β : Type} {r : α → β → Prop} (b : Readback r) (x : α) :
    b.read (b.put x) = x :=
  b.recovers (b.represents x)

theorem Inline.Sound.read_value (hf : f.Sound M N) (δ : TyEnv n) (t : Term F Fin.elim0 a)
    (h : (relation T U δ a).readable) :
    ((relation T U δ a).back h).read (@Term.value _ U _ _ N (f.closed t) δ) =
      @Term.value _ (types T) _ _ M t δ :=
  ((relation T U δ a).back h).recovers (hf.value δ t)

end Silmaril.Logic.Lem.Numeric.Vector.Church
