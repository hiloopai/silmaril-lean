module

public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundRunsOrder.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- Safety by mode together with the effect predicate for this release. -/
def CJudg.ValidOrder (j : CJudg T 𝓔) : Prop := j.SafeRuns ∧ CJudg.EffR j

/-- Interpret equations by the selected run equality and typings by validity on the order. -/
def CJudg.SemOrder (E : Bool → EqSemRuns T) : CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRuns (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRuns (E b) L t t' M
  | j@(.reg _ _ _ _ _) => CJudg.ValidOrder j
  | j@(.lab _ _ _ _) => CJudg.ValidOrder j

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Use the supplied safety interpretation for typings while retaining SC run effects and equality. -/
def CJudg.SemInOrder
    (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T) :
    CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRuns (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRuns (E b) L t t' M
  | j@(.reg _ _ _ _ _) => Specified.Ref.CJudg.SafeIn 𝒮 j ∧ CJudg.EffR j
  | j@(.lab _ _ _ _) => Specified.Ref.CJudg.SafeIn 𝒮 j ∧ CJudg.EffR j

/-- Law satisfaction with the revised effect clause in typing premises. -/
def _root_.SSA.V4b3f8f5b.SC.EqSemRuns.SatOrder (E : EqSemRuns T) (𝓔 : CEffAlg T) (Ax : CAx T)
    (b : Bool) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ},
    RunOrder.Ref.CLaw 𝓔 Ax (fun j => CJudg.ValidOrder j) b L r r' P → (scRuns T).ValidReg L r P →
    (scRuns T).ValidReg L r' P → CEqRegRuns E L r r' P

theorem _root_.SSA.V4b3f8f5b.SC.EqSemRuns.SatOrder.mono {E : EqSemRuns T} {𝓔 : CEffAlg T} {Ax : CAx T}
    (h : SC.EqSemRuns.SatOrder E 𝓔 Ax true) : SC.EqSemRuns.SatOrder E 𝓔 Ax false :=
  fun hl => h hl.thr

/-- Cancellation of choice against a total deterministic region under the two nonblocking premises. -/
def _root_.SSA.V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E : EqSemRuns T) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r r' : CTm T Γ ξ l .reg}
    {δ δ' : Fx},
    (scRuns T).ValidReg L r P → SC.CEffRegR L r P δ → δ.has .nb →
    CValidRegT L r' P → SC.CEffRegR L r' P δ' → δ'.has .det → δ'.has .nb →
    CEqRegRuns E L (CTm.choice r r') r' P → CEqRegRuns E L r r' P

section RoInv

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

/-- Read-only invariance with a lockset-free invariant in partial mode. -/
def SafeRel.RoInvAtR (R : Designated.Ref.SafeRel T) (μ : Mode) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ}
    {r : CTm T Γ ξ l .reg} {δ : Fx}, R.ValidReg L r P → SC.CEffRegR L r P δ → δ.ro →
    (μ = .part → F'.LocksetFree) → ∀ φ : Fx,
    R.ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F)

theorem scRuns_roInvAtR (hW1 : NomSepAlg.W1 𝔸 W) : SafeRel.RoInvAtR (scRuns T) .part :=
  fun hv he hro hlf φ =>
    scRuns_roInv_leRet hW1 (.inl (hlf rfl)) hv
      (fun γ q hq D hD hqD => (he .ro hro γ q hq D hD hqD).2) φ

end RoInv

end SSA.V4b3f8f5b.Ref
