module

public import Silmaril.SSA.ImplementationMaps.Defs

/-! Examples of the generator obligations in Krishnaswami's §7.1. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

theorem actions_logic (b : (f : S.EOp) → Option (Body I f)) : Logic (Syntax.actions b) := by
  constructor <;> intros <;> first | rfl | assumption | (rename_i h γ; exact h γ)

theorem identity_term {p : S.CTy} (t : RTm I Γ l p) :
    (Syntax.actions fun _ => none).term t = t := by
  induction t <;> simp only [Syntax.term, *] <;> rfl

theorem identity_label (L : LTyR I Γ l) : (Syntax.actions fun _ => none).label L = L := by
  induction L <;> simp only [Syntax.label, *]; rfl

theorem identity_rules (U : Specs I) (E : EffAlg I) :
    Rules (Effects.identity (fun _ => none) E) U U := by
  refine ⟨⟨fun _ _ _ e => ⟨e, rfl, rfl, rfl⟩, fun h => ⟨rfl, h⟩, ?_⟩,
    actions_logic _, ?_, ?_, ?_⟩
  · intro f t h; cases h
  · intro Γ Δ l L r s P h σ
    left
    rw [identity_term, identity_term, identity_label]
    exact h
  · intro Γ l f t h; cases h
  · intro Γ A r h; rwa [identity_term]

end SSA.Ref.ImplementationMaps.Proofs
