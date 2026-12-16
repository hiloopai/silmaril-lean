module

public import Silmaril.SSA.Refinement.RunValidity.Institution
public import Silmaril.SSA.Refinement.RunValidity.ReadOnly
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStd.Thms

/-! Soundness of **Neel Krishnaswami**'s annotated concurrent proofs
for decision 67 partial triples. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Refinement.RunValidity

open Nom Ref
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : ModelD16 A S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable {𝓔 : CEffAlg9BA T} {j : CJudg9BA T 𝓔} {Es : EffSemD16 I}

/-- Replace only the safety reading of partial typings. Preserve effects
and the full total-mode test. For equations the old validity test checks
both sides. As with `CJudg9BA.Valid`, equality itself is separate. -/
def Valid (Es : EffSemD16 I) : CJudg9BA T 𝓔 → Prop
  | .reg .part L r P ε => Institution.Region L r P ∧ CEffReg9BA Es L r P (𝓔.fx ε)
  | .lab .part L t K => Institution.Label L t K ∧ CEffLab9BA Es L t K
  | j => j.Valid Es

/-- Any route to annotated validity suffices, including a proof with
effect-transfer rules enabled if their semantic premises were discharged. -/
theorem of_annotated (h : j.Valid Es) : Valid Es j := by
  unfold Valid
  split <;> first | exact ⟨Institution.region_iff.mpr (region_of_safe h.1), h.2⟩
                  | exact ⟨Institution.label_iff.mpr (label_of_safe h.1), h.2⟩ | exact h

/-- Standard effects. No equality oracle is needed with the two inner
effect-transfer rules disabled. The remaining premises are those of T1. -/
theorem sound_std {Sg : SpecsD16 I} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop}
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
    (hl : ∀ a, I.mach.LocalAct a) (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hr : ¬ R false .eqEffectReg) (ht : ¬ R false .eqEffectLab)
    (d : CDerOn9BA Sg 𝓔 Ax R j) : Valid (EffSemD16.std he hi hw hl) j :=
  of_annotated (CDerOn9BA.valid_std he hi hw hl hs hr ht d)

end SSA.Refinement.RunValidity
