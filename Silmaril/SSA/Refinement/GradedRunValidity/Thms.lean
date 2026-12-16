module

public import Silmaril.SSA.Refinement.RunValidityBridge.Contracts
public import Silmaril.SSA.Refinement.RunValidity.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffStd.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, decision 67 at
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f` and B2′ at
`6e048a653d77c3682827cb4f9676d39c2986063a`. This Silmaril extension
interprets graded partial typings on runs. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Refinement.GradedRunValidity

open Ref RunValidity
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : ModelD16 A S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T}
  {j : Graded.CJudg T 𝓔} {Es : EffSemD16 I}

/-- Read partial typings as institutional run contracts. Total typings
and the two safety checks of an equation keep their annotated meaning. -/
def Contract : Graded.CJudg T 𝓔 → Prop
  | .reg .part L r P _ => Institution.Region L r P
  | .lab .part L t K => Institution.Label L t K
  | j => j.Safe

/-- The effect clause is Krishnaswami's for every judgment. Stating
validity does not require the action predicates to be correct. -/
def Valid (Es : EffSemD16 I) (j : Graded.CJudg T 𝓔) : Prop := Contract j ∧ j.Eff Es

theorem contract_of_safe (h : j.Safe) : Contract j := by
  unfold Contract
  split <;> first | exact Institution.region_iff.mpr (region_of_safe h)
                  | exact Institution.label_iff.mpr (label_of_safe h) | exact h

theorem of_annotated (h : j.Valid Es) : Valid Es j :=
  ⟨contract_of_safe h.1, h.2⟩

/-- T1 for standard effects. B2′ requires both action laws. Disabling
the two inner effect-transfer rules avoids any equality premise. -/
theorem sound_std {Sg : SpecsD16 I} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop}
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
    (hl : ∀ a, I.mach.LocalAct a) (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (ha : 𝓔.ActValid) (hr : ¬ R false .eqEffectReg) (ht : ¬ R false .eqEffectLab)
    (d : Graded.CDerOn Sg 𝓔 Ax R j) : Valid (EffSemD16.std he hi hw hl) j :=
  of_annotated (Graded.CDerOn.valid_std he hi hw hl hs ha hr ht d)

variable {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- Direct reading with the live-stop test of `SSA.SC.Pool.ValidRuns`. -/
theorem region_iff {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} :
    Valid Es (Graded.CJudg.reg (𝓔 := 𝓔) .part L r P ε) ↔
      (Bridge.livePart T).ValidReg L r P ∧ CEffReg9BA Es L r P (𝓔.fx ε) :=
  and_congr_left' Bridge.region_iff.symm

theorem label_iff {t : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k} :
    Valid Es (Graded.CJudg.lab (𝓔 := 𝓔) .part L t K) ↔
      (Bridge.livePart T).ValidLab L t K ∧ CEffLab9BA Es L t K :=
  and_congr_left' Bridge.label_iff.symm

/-- View the same judgment in the earlier calculus by restoring its
algebra's two proof fields. Modes, flags, assertions and grades are unchanged. -/
def bundle (ha : 𝓔.ActValid) : Graded.CJudg T 𝓔 → CJudg9BA T (𝓔.bundle ha)
  | .reg μ L r P ε => .reg μ L r P ε
  | .lab μ L t K => .lab μ L t K
  | .eqReg b L r r' P => .eqReg b L r r' P
  | .eqLab b L t t' K => .eqLab b L t t' K

/-- Both interpretations agree with the earlier API on bundled judgments. -/
theorem bundle_annotated_iff (ha : 𝓔.ActValid) : (bundle ha j).Valid Es ↔ j.Valid Es := by
  cases j <;> first | rfl | (cases ‹Mode› <;> rfl)

theorem bundle_iff (ha : 𝓔.ActValid) : RunValidity.Valid Es (bundle ha j) ↔ Valid Es j := by
  cases j <;> first | rfl | (cases ‹Mode› <;> rfl)

end SSA.Refinement.GradedRunValidity
