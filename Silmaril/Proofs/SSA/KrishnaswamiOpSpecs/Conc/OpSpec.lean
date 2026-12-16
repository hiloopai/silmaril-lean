module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.OpSpec.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/OpSpec.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

namespace OpSpec

variable {T : ThrModel I 𝒩} {f : S.EOp} (sp : OpSpec T f) {Γ : Ctx S}

variable {sp}

theorem Exch.proof_congrOn {a : sp.AnnIn Γ} {v v' : Tm S .pure Γ (S.esrc f)} {e : Tm S .pure Γ sp.G}
    {F : CAssn T Γ} {F' : CAssn T (S.etrg f :: Γ)} (h : Exch a v e F F')
    (hv : ∀ γ, (F.sat γ).Nonempty → I.val v γ = I.val v' γ) : Exch a v' e F F' := by
  rintro γ p ⟨p₁, p₂, h₁, h₂, hj⟩
  have e0 : I.val v γ.1 = I.val v' γ.1 := hv γ.1 ⟨p₁, h₁⟩
  have h₂' : p₂ ∈ sp.take (a.at γ.1) (I.val v γ.1) (I.val e γ.1) γ.2 := by
    rw [e0]
    exact h₂
  obtain ⟨q₁, q₂, k₁, k₂, kj⟩ := h γ ⟨p₁, p₂, h₁, h₂', hj⟩
  have k₁' : q₁ ∈ sp.put (a.at γ.1) (I.val v γ.1) (I.val e γ.1) γ.2 := k₁
  rw [e0] at k₁'
  exact ⟨q₁, q₂, k₁', k₂, kj⟩

end OpSpec

namespace Spec

variable {T : ThrModel I 𝒩} {f : S.EOp} (sp : Spec I f) {Γ : Ctx S}

theorem proof_lift_exch_iff (a : (sp.lift T).AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) (F : CAssn T Γ) (F' : CAssn T (S.etrg f :: Γ)) :
    OpSpec.Exch a v e F F' ↔ F.wk.Entails F' := by
  constructor
  · intro h γ p hp
    obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := h γ ⟨p, emp, hp, rfl, join_emp p⟩
    obtain rfl : p₁ = emp := h₁
    rwa [join_func (join_comm hj) (join_emp p₂)]
  · intro h γ p ⟨p₁, p₂, h₁, h₂, hj⟩
    obtain rfl : p₂ = emp := h₂
    rw [join_func hj (join_emp p₁)]
    exact ⟨emp, p₁, rfl, h γ h₁, join_comm (join_emp p₁)⟩

end Spec

end Ref

end SSA.Designated
