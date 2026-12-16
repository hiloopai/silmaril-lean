module

public import Silmaril.SSA.LocalOutcomes.Defs
public import Silmaril.SSA.Krishnaswami.Ref.Judge.Thms

/- Neel Krishnaswami, ssa-v2, lab-assertions-theory.md (I9) and §6.4.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {𝓔 : EffAlg I} {Γ : Ctx S} {l k k' : S.LTy}

/-- (I9) on *specified* states only. The image under `some` embeds
primitive exits in the outcome type. A primitive cannot diverge. -/
def I9 (Sg : Specs I) : Prop :=
  ∀ f a b h, h ∈ (Sg.sp f).pre a b →
    ∃ O, I.mach.step ⟨f, a⟩ h = some O ∧ ∀ g w, Join h g w →
      Fits (some '' O) g ∧ ∃ O', I.mach.step ⟨f, a⟩ w = some O' ∧
        some '' O' = tensor (some '' O) g

/-- Locality for every environment satisfying the region precondition. -/
def Region (r : RTm I Γ l .reg) (P : Assn I Γ) : Prop :=
  ∀ γ, Local I.M (r.den γ) (P.sat γ)

/-- Locality is needed only for exits whose label effect has `nb`. -/
def Label (t : RTm I Γ l (.lab k)) (K : LTyR I Γ k) : Prop :=
  ∀ γ e, (K.fx e).nb → Local I.M (t.den γ e) (K.at γ e)

end SSA.LocalOutcomes
