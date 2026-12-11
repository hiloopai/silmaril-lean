module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Canonical.Defs
public import Silmaril.Logic.Lem.Numeric.Vector.Church.Satisfaction
import Silmaril.Proofs.Logic.Lem.Numeric.Vector.Church.Canonical

/-! # Two-way preservation of universal assertions by input normalization -/

public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church

open Core (Term Fragment Ctx TypeModel Model Val TyEnv Env)
variable {F G : Fragment} {n d : Nat} {Γ : Ctx n d} {T U : TypeModel}
  {M : @Model (types T) F} {N : @Model U G}
  (D : @Pattern.Includes U _ _ N (@Core.Data.model U))
  (L : @Pattern.Includes U _ _ N (@Core.Lists.model U))

/-- Evaluation on an unrestricted input is exactly reading and re-encoding it. -/
theorem eval_normalize (δ : TyEnv n) (a : Core.Ty n) (h : (relation T U δ a).readable)
    (ρ : @Env _ _ U δ Γ) (y : @Val _ U δ (translate a)) :
    letI := U
    (normalize D.hom L.hom a).eval N δ ρ y =
      ((relation T U δ a).back h).put (((relation T U δ a).back h).read y) :=
  Proofs.eval_normalize D L δ a h ρ y

theorem Readback.put_inj {α β : Type} {r : α → β → Prop} (e : Readback r) {x y : α} :
    e.put x = e.put y ↔ x = y :=
  (Function.LeftInverse.injective e.read_put).eq_iff

theorem normalize_idempotent (δ : TyEnv n) (a : Core.Ty n) (h : (relation T U δ a).readable)
    (ρ : @Env _ _ U δ Γ) (y : @Val _ U δ (translate a)) :
    letI := U
    let f := (normalize D.hom L.hom a).eval N δ ρ
    f (f y) = f y := by
  simp only [eval_normalize D L δ a h, Readback.read_put]

variable (p : Core.Sentence F) (impl : Inline.On G (Lem.ToHOL.refs p.body))
  (h : ∀ δ i, (relation T U δ (p.ctx i)).readable)

theorem readEnv_putEnv (δ : TyEnv p.params) (ρ : @Env _ _ (types T) δ p.ctx) :
    readEnv p h δ (putEnv p h δ ρ) = ρ :=
  funext fun i => ((relation T U δ _).back (h δ i)).read_put _

theorem Inline.eval_canonical (δ : TyEnv p.params) (sound : impl.Sound M N δ)
    (σ : @Env _ _ U δ (fun i => translate (p.ctx i))) :
    @Term.eval _ U _ N δ _ _ _ (Inline.canonical D.hom L.hom p impl).body σ =
      @Term.eval _ (types T) _ M δ _ _ _ p.body (readEnv p h δ σ) :=
  Proofs.eval_canonical D L p impl h δ sound σ

variable (sound : ∀ δ, impl.Sound M N δ)
include h sound

/-- Neither side restricts its valuations. Only the global instances
in the original body need implementation proofs. -/
theorem Inline.canonical_iff :
    (Inline.canonical D.hom L.hom p impl).holds ⟨U, N⟩ ↔ p.holds ⟨types T, M⟩ := by
  have hv δ σ := Inline.eval_canonical D L p impl h δ (sound δ) σ
  exact ⟨fun hp δ ρ => readEnv_putEnv p h δ ρ ▸ (hv δ _).symm.trans (hp δ (putEnv p h δ ρ)),
    fun hp δ σ => (hv δ σ).trans (hp δ _)⟩

open HOL4.FromLem.Family in
theorem Inline.canonical_hol4_iff (v : Supply) :
    HOL4.FromLem.Family.family.holds ⟨U, N⟩ (HOL4.FromLem.Family.sentence v (Inline.canonical D.hom L.hom p impl)) ↔
      p.holds ⟨types T, M⟩ :=
  (sat_iff v _ _).trans (Inline.canonical_iff D L p impl h sound)

theorem Inline.canonical_isabelle_iff :
    (ToIsabelle.translate (Inline.canonical D.hom L.hom p impl)).holds (ToIsabelle.expand ⟨U, N⟩) ↔
      p.holds ⟨types T, M⟩ := by
  rw [ToIsabelle.satisfaction, ToIsabelle.restrict_expand]
  exact Inline.canonical_iff D L p impl h sound

omit h sound
variable (g : Core.Hom Core.Data.fragment G) (l : Core.Hom Core.Lists.fragment G)

theorem normalize_free (a : Core.Ty n) : SlotFree (normalize (Γ := Γ) g l a) :=
  Proofs.normalize_free g l a

theorem Inline.canonical_free (clean : ∀ r hr, SlotFree (impl r hr)) :
    (∀ i, Plain ((Inline.canonical g l p impl).ctx i)) ∧ SlotFree (Inline.canonical g l p impl).body :=
  ⟨fun _ => translate_plain _, Proofs.canonical_free p impl g l clean⟩

end Silmaril.Logic.Lem.Numeric.Vector.Church
