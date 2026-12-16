module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EraseEq.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolHolesT3.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.EraseEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseEq.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open Ref

namespace Ref

variable {T : ThrModelD16 I}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) {ν : Mode}

section Follows

include hS hI hE hE'

/-- **The equation followsGraded every typing for `observe-discard`**, by (S7): the body has the type of
the `observe`, with the rules of its typing. -/
theorem CTm9BA.ObsDiscard.followsGraded :
    ∀ j : Graded.CJudg T 𝓔, Graded.CDerOn Sg 𝓔 Ax R j → j.Follows Sg Ax R b ν CTm9BA.ObsDiscard :=
  CTm9BA.ObsDiscard.proof_followsGraded hS hI hE hE'

end Follows

variable (hP : CRuleD16.HasPart R) {μ : Mode} {L : LTyRD16 T.parts Γ l}

include hS hI hE hE' hP

/-- **A typed region is equal to its erasure** ((S12), for a region with no thread former): from
a typing of `r` at `P`, in a mode that `ν` is below, the equation `r = ⌊r⌋ : P` is derivable, and
`⌊r⌋` is typed at `P` in the mode `ν` with the same rules, at an effect with every predicate of
that of `r`. -/
theorem Graded.CDerOn.erase_reg {r : CTm9BA T Γ ξ l .reg} {u : LTm S ξ.ctx l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ)
    (hu : r.erase = some u) :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L r (u.embAt T ξ) P) ∧
      ∃ ε' : 𝓔.E Γ, Graded.CDerOn Sg 𝓔 Ax R (.reg ν L (u.embAt T ξ) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  h.follows_steps_reg hS hI hE hE' hP CTm9BA.ObsDiscard.substClosed
    (CTm9BA.ObsDiscard.followsGraded hS hI hE hE') hν (CTm9BA.erase_steps hu)

/-- **A typed label term is equal to its erasure.** -/
theorem Graded.CDerOn.erase_lab {k : S.LTy} {t : CTm9BA T Γ ξ l (.lab k)} {u : LTm S ξ.ctx l (.lab k)}
    {M : LTyRD16 T.parts Γ k} (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ)
    (hu : t.erase = some u) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L t (u.embAt T ξ) M) ∧ Graded.CDerOn Sg 𝓔 Ax R (.lab ν L (u.embAt T ξ) M) :=
  h.follows_steps_lab hS hI hE hE' hP CTm9BA.ObsDiscard.substClosed
    (CTm9BA.ObsDiscard.followsGraded hS hI hE hE') hν (CTm9BA.erase_steps hu)

/-- **(S12), for a region with no thread former: a typed region and its erasure have the same
runs in every program.**  They are equal by programs with holes on the machine of threads, if the
specifications of the actions are valid and the two sides of each axiom are equal at the type when
they are valid. -/
theorem Graded.CDerOn.erase_ctxEq [Nonempty T.Fml] (hEq : I.mach.Equivariant) (hNI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {s s' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ},
      Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)
    {r : CTm9BA T Γ ξ l .reg} {u : LTm S ξ.ctx l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (hu : r.erase = some u) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA (u.embAt T ξ)) :=
  Graded.CDerOn.ctxEq_inner hEq hNI hW1 hLoc hSg hAx h𝓔
    (Graded.CDer.toOn
      (h.erase_reg hS hI hE hE' hP (b := false) (Mode.Below.refl μ) hu).1)

end Ref

end SSA
