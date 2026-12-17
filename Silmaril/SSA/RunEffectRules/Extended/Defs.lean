module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.RunEffects.Acquire.Defs

/-! Silmaril's additive rules for Neel Krishnaswami's §6 (M3) and §7.9 proposals
to admit outer equations and the nonblocking whole-lock generator. -/

@[expose] public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- Instances of the published rules plus partial subsumption, total
effect transfer and whole-lock acquisition. Each needs permission
for its corresponding typing rule. -/
inductive ExtendedOn (Sg : Specs I.toInterpretation) (𝓔 : CEffAlg T) (Ax : CAx T)
    (allow : Bool → SSA.Ref.CRuleD16 → Prop) : CJudg T 𝓔 → Prop where
  | node {c j} {X : CJudg T 𝓔 → Prop} : allow j.flag c → Guard c j →
      RunOrder.Ref.CStep Sg.lift 𝓔 Ax X c j →
      (∀ a, X a → ExtendedOn Sg 𝓔 Ax allow a) → ExtendedOn Sg 𝓔 Ax allow j
  | subReg {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool} {H L : LTyR T.parts Γ l}
      {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ} :
      allow false .eqEffectReg →
      ExtendedOn Sg 𝓔 Ax allow (.eqReg b H r r' P) →
      ExtendedOn Sg 𝓔 Ax allow (.reg .part L r' P ε) →
      ExtendedOn Sg 𝓔 Ax allow (.reg .part L r P ε)
  | subLab {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {b : Bool} {H L : LTyR T.parts Γ l}
      {N : LTyR T.parts Γ k} {t t' : CTm T Γ ξ l (.lab k)} :
      allow false .eqEffectLab →
      ExtendedOn Sg 𝓔 Ax allow (.eqLab b H t t' N) →
      ExtendedOn Sg 𝓔 Ax allow (.lab .part L t' N) →
      ExtendedOn Sg 𝓔 Ax allow (.lab .part L t N)
  | eqEffectReg {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε₀ ε : 𝓔.E Γ} :
      allow false .eqEffectReg →
      ExtendedOn Sg 𝓔 Ax allow (.reg .tot L r P ε₀) →
      ExtendedOn Sg 𝓔 Ax allow (.eqReg true L r r' P) →
      ExtendedOn Sg 𝓔 Ax allow (.reg .part L r' P ε) →
      ExtendedOn Sg 𝓔 Ax allow (.reg .tot L r P ε)
  | eqEffectLab {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
      {N₀ N : LTyR T.parts Γ k} {t t' : CTm T Γ ξ l (.lab k)} :
      allow false .eqEffectLab →
      ExtendedOn Sg 𝓔 Ax allow (.lab .tot L t N₀) → N₀.set Fx.none = N.set Fx.none →
      ExtendedOn Sg 𝓔 Ax allow (.eqLab true L t t' N) →
      ExtendedOn Sg 𝓔 Ax allow (.lab .part L t' N) →
      ExtendedOn Sg 𝓔 Ax allow (.lab .tot L t N)
  | acquire1 {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l}
      {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)}
      {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {ε ε' : 𝓔.E Γ} :
      allow false .acquire1 → (μ = .tot → Below R.lv m O) →
      ExtendedOn Sg 𝓔 Ax allow (.reg μ L r ((((Designated.Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
        (heldA 1 one_pos (le_refl 1) v.lg R)).star F) ε) →
      ((acquireFx 1).both (𝓔.fx ε)).le (𝓔.fx ε') →
      ExtendedOn Sg 𝓔 Ax allow (.reg μ L (.acquire v r)
        (((Designated.Ref.obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) ε')

end SSA.RunEffects.Judgment
