module

public import Silmaril.SSA.Refinement.RunValidityBridge.Contracts
public import Silmaril.SSA.Refinement.RunValidityBridge.Posts
public import Silmaril.SSA.Refinement.RunValidityBridge.Stop
public import Silmaril.SSA.Refinement.RunValidity.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, decision 67 at
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. Correspondence with his
`SC/Thread/PoolValid.lean` at `6e048a653d77c3682827cb4f9676d39c2986063a`.
The effect predicate stays separate. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.RunValidity.Bridge

open Ref
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : ModelD16 A S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {𝓔 : CEffAlg9BA T} {Es : EffSemD16 I} {L : LTyRD16 T.parts Γ l}

/-- Convert the conclusion of `of_annotated` or `sound_std` exactly,
keeping the requested effect. -/
theorem region_typing_iff {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} :
    RunValidity.Valid Es (CJudg9BA.reg (𝓔 := 𝓔) .part L r P ε) ↔
      (livePart T).ValidReg L r P ∧ CEffReg9BA Es L r P (𝓔.fx ε) :=
  and_congr_left' region_iff.symm

theorem label_typing_iff {t : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k} :
    RunValidity.Valid Es (CJudg9BA.lab (𝓔 := 𝓔) .part L t K) ↔
      (livePart T).ValidLab L t K ∧ CEffLab9BA Es L t K :=
  and_congr_left' label_iff.symm

end SSA.Refinement.RunValidity.Bridge
