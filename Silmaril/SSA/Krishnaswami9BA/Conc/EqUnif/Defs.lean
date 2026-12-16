module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqUnif.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSafe.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.TermPure.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.ValidTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqUnif.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- What the rule `det` asks of an equality of thread trees: a region that is valid and not
blocked is equal to a region that is valid in the total mode, deterministic and not blocked, if
their ghost choice is equal to the second. -/
def EqSemD16.DetSound9BA (E : EqSemD16 T) (Es : EffSemD16 I) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {r r' : CTm9BA T Γ ξ l .reg}
    {δ δ' : Fx},
    CValidReg9BA L r P → CEffReg9BA Es L r P δ → δ.has .nb →
    CValidRegT9BA L r' P → CEffReg9BA Es L r' P δ' → δ'.has .det → δ'.has .nb →
    CEqReg9BA E L (CTm9BA.choice r r') r' P → CEqReg9BA E L r r' P

/-- "Both sides are safe" has what the rule `det` asks: both sides are typed. -/
theorem EqSemD16.ofSafe_detSound9BA (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (Es : EffSemD16 I) : (EqSemD16.ofSafe T hE hW1).DetSound9BA Es :=
  fun hv _ _ _ _ _ _ h γ q hq D hD hqD =>
    ⟨(hv γ q hq D hD hqD).names hE hW1 hD hqD, (h γ q hq D hD hqD).2⟩

section Rules

variable {E : EqSemD16 T} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- The rule `eq-meet`: an equation at `M` and at `M'` is one at `M ∧ M'`. -/
theorem CEqLab9BA.meet {M M' : LTyRD16 T.parts Γ k} {t t' : CTm9BA T Γ ξ l (.lab k)}
    (h : CEqLab9BA E L t t' M) (h' : CEqLab9BA E L t t' M') : CEqLab9BA E L t t' (M.meet M') :=
  fun γ e q hq D hD hqD => by
    rw [LTyRD16.at_meet] at hq
    exact hq.elim (fun h1 => h γ e q h1 D hD hqD) fun h1 => h' γ e q h1 D hD hqD

end Rules

end Ref

end SSA
