module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EraseEq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLift.SC.Conc.EraseEq

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/EraseEq.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.

Silmaril replays the author's observe-discard argument using the revised
rule set for the body and the equation.
-/

public section

namespace SSA.V2cf150ea

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Model 𝔸 𝒟 W}

namespace Ref

variable {T : ThrModel I.toInterpretation 𝒩}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}
    {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) {ν : Mode}

section Follows

include hS hI hE hE'

/-- **The equation follows every typing for `observe-discard`**, by (S7): the body has the type of
the `observe`, with the rules of its typing. -/
theorem CTm.ObsDiscard.follows :
    ∀ j : CJudg T 𝓔, CDerOn Sg.lift 𝓔 Ax R j → CJudg.Follows Sg.lift Ax R b ν CTm.ObsDiscard j :=
  Proofs.obsDiscard_follows hS hI hE hE'

end Follows

variable (hP : CRuleD16.HasPart R) {μ : Mode} {L : LTyR T.parts Γ l}

include hS hI hE hE' hP

/-- **A typed region is equal to its erasure** ((S12), for a region with no thread former): from
a typing of `r` at `P`, in a mode that `ν` is below, the equation `r = ⌊r⌋ : P` is derivable, and
`⌊r⌋` is typed at `P` in the mode `ν` with the same rules, at an effect with every predicate of
that of `r`. -/
theorem CDerOn.erase_reg {r : CTm T Γ ξ l .reg} {u : LTm S ξ.ctx l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ)
    (hu : r.erase = some u) :
    CDer Sg.lift 𝓔 Ax (.eqReg b L r (Designated.LTm.embAt T ξ u) P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn Sg.lift 𝓔 Ax R (.reg ν L (Designated.LTm.embAt T ξ u) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  CDerOn.follows_steps_reg hS hI hE hE' hP CTm.ObsDiscard.substClosed
    (CTm.ObsDiscard.follows hS hI hE hE') h hν (CTm.erase_steps hu)

/-- **A typed label term is equal to its erasure.** -/
theorem CDerOn.erase_lab {k : S.LTy} {t : CTm T Γ ξ l (.lab k)} {u : LTm S ξ.ctx l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ)
    (hu : t.erase = some u) :
    CDer Sg.lift 𝓔 Ax (.eqLab b L t (Designated.LTm.embAt T ξ u) M) ∧
      CDerOn Sg.lift 𝓔 Ax R (.lab ν L (Designated.LTm.embAt T ξ u) M) :=
  CDerOn.follows_steps_lab hS hI hE hE' hP CTm.ObsDiscard.substClosed
    (CTm.ObsDiscard.follows hS hI hE hE') h hν (CTm.erase_steps hu)

/-- Successful erasure yields equality in programs with holes on the thread machine. -/
theorem CDerOn.erase_ctxEq [Nonempty T.Fml] (hEq : I.mach.Equivariant) (hNI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid) (hA1 : 𝓔.NoAcquire1)
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {r : CTm T Γ ξ l .reg} {u : LTm S ξ.ctx l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) (hu : r.erase = some u) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill (Designated.LTm.embAt T ξ u)) :=
  CDerOn.ctxEq_inner hEq hNI hW1 hLoc hSg hAx h𝓔 (fun _ _ => hA1)
    (V60339516.Ref.CDer.toOn
      (CDerOn.erase_reg hS hI hE hE' hP h (b := false) (Mode.Below.refl μ) hu).1)

end Ref

end SSA.V2cf150ea
