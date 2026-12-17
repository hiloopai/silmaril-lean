module

public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundPoolRuns.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolUnifEqRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundRunsOrder.lean
   Revision 91606423ed9193770e48350c67aa21fd6071f21c.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-sound-runs.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- Require run safety and the run effect clause. -/
def _root_.SSA.Designated.Ref.CJudg.ValidOrder (j : CJudg T 𝓔) : Prop := j.SafeRuns ∧ j.EffR

/-- Interpret equations by run equality and typings by `ValidOrder`. -/
def _root_.SSA.Designated.Ref.CJudg.SemOrder (E : Bool → EqSemRuns T) : CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRuns (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRuns (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.ValidOrder
  | j@(.lab _ _ _ _) => j.ValidOrder

/-- Interpret a region or label equation before choosing its rule flag. -/
def _root_.SSA.Designated.Ref.CEqJ.HoldsRuns (E : EqSemRuns T) : CEqJ T → Prop
  | .reg L r r' P => CEqRegRuns E L r r' P
  | .lab L t t' M => CEqLabRuns E L t t' M

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Interpret typings by the chosen safety relation and run effects, and equations on runs. -/
def _root_.SSA.Designated.Ref.CJudg.SemInOrder
    (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T) :
    CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRuns (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRuns (E b) L t t' M
  | j@(.reg _ _ _ _ _) => Specified.Ref.CJudg.SafeIn 𝒮 j ∧ j.EffR
  | j@(.lab _ _ _ _) => Specified.Ref.CJudg.SafeIn 𝒮 j ∧ j.EffR

/-- With empty stop post, the equality must imply forward pool refinement. -/
def _root_.SSA.SC.EqSemRuns.InOrder (E : EqSemRuns T) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} {D : Finset 𝔸}
    {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    E.Rel Q (fun _ => ∅) D c c' p → _root_.SSA.Pool.LeRet I.Mt T.sem D c c' p

/-- Validate the enabled laws using premises with run safety and run effects. -/
def _root_.SSA.SC.EqSemRuns.SatOrder (E : EqSemRuns T) (𝓔 : CEffAlg T) (Ax : CAx T)
    (b : Bool) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ},
    CLaw 𝓔 Ax (fun j => j.ValidOrder) b L r r' P → (scRuns T).ValidReg L r P →
    (scRuns T).ValidReg L r' P → CEqRegRuns E L r r' P

/-- Satisfaction for the outer flag implies satisfaction for the inner flag. -/
theorem _root_.SSA.SC.EqSemRuns.SatOrder.mono {E : EqSemRuns T} {𝓔 : CEffAlg T} {Ax : CAx T}
    (h : E.SatOrder 𝓔 Ax true) : E.SatOrder 𝓔 Ax false :=
  fun hl => h hl.thr

/-- Choice absorption by a total deterministic region must imply equality under the indicated nonblocking effects. -/
def _root_.SSA.SC.EqSemRuns.DetSoundOrder (E : EqSemRuns T) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r r' : CTm T Γ ξ l .reg}
    {δ δ' : Fx},
    (scRuns T).ValidReg L r P → CEffRegR L r P δ → δ.has .nb →
    CValidRegT L r' P → CEffRegR L r' P δ' → δ'.has .det → δ'.has .nb →
    CEqRegRuns E L (CTm.choice r r') r' P → CEqRegRuns E L r r' P

/-- The pool equality supplies the refinement needed for effect replacement. -/
theorem _root_.SSA.SC.EqSemRuns.pool_inOrder (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSemRuns.pool T hE hI hW1 hL).InOrder :=
  fun h => h.2.2.1

section RoInv

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

/-- Safety under read-only invariance with the run effect clause. Partial mode requires a lockset-free invariant. -/
def _root_.SSA.Designated.Ref.SafeRel.RoInvAtR (R : Designated.Ref.SafeRel T) (μ : Mode) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ}
    {r : CTm T Γ ξ l .reg} {δ : Fx}, R.ValidReg L r P → CEffRegR L r P δ → δ.ro →
    (μ = .part → F'.LocksetFree) → ∀ φ : Fx,
    R.ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F)

/-- Partial validity on runs admits read-only invariance. -/
theorem _root_.SSA.Designated.Ref.scRuns_roInvAtR (hW1 : NomSepAlg.W1 𝔸 W) : (scRuns T).RoInvAtR .part :=
  fun hv he hro hlf φ =>
    scRuns_roInv_leRet hW1 (.inl (hlf rfl)) hv
      (fun γ q hq D hD hqD => (he .ro hro γ q hq D hD hqD).2) φ

end RoInv

end Ref

end SSA.RunOrder

namespace SSA.Ref.CJudg
export _root_.SSA.Designated.Ref.CJudg (ValidOrder SemOrder SemInOrder)
end SSA.Ref.CJudg

namespace SSA.Ref.CEqJ
export _root_.SSA.Designated.Ref.CEqJ (HoldsRuns)
end SSA.Ref.CEqJ

namespace SSA.Designated.SC.EqSemRuns
export _root_.SSA.SC.EqSemRuns (InOrder SatOrder DetSoundOrder pool_inOrder)
end SSA.Designated.SC.EqSemRuns

namespace SSA.SC.EqSemRuns.SatOrder
end SSA.SC.EqSemRuns.SatOrder

namespace SSA.Designated.SC.EqSemRuns.SatOrder
export _root_.SSA.SC.EqSemRuns.SatOrder (mono)
end SSA.Designated.SC.EqSemRuns.SatOrder

namespace SSA.Ref.SafeRel
export _root_.SSA.Designated.Ref.SafeRel (RoInvAtR)
end SSA.Ref.SafeRel

namespace SSA.Ref
export _root_.SSA.Designated.Ref (scRuns_roInvAtR)
end SSA.Ref
