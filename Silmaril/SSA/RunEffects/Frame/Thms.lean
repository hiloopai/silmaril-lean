module

public import Silmaril.SSA.RunEffects.Structural.Thms
import Silmaril.Proofs.SSA.RunEffects.Frame

/-! (E7) of **Neel Krishnaswami**, §7.2, in both modes. For the fifth
observation it suffices to rule out reachable faults in the single
tree whose effect is being framed. -/

public section

namespace SSA.RunEffects.Reserved

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

theorem NbR.frame (hw : NomSepAlg.W1 A W)
    (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
    {f pf : Part A W F} (dom : NoFault.Domain M sem (fun _ => ∅) D c p)
    (h : NbR M sem (fun _ => ∅) D c p) (j : SepAlg.Join p f pf) : NbR M sem (fun _ => ∅) D c pf :=
  Proofs.nb_frame hw hs dom h j

end SSA.RunEffects.Reserved

namespace SSA.RunEffects.Reserved

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {μ : Mode} {L L' : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}
  {r r' : CTm T Γ ξ l .reg} {t t' : CTm T Γ ξ l (.lab k)} {P : CAssn T Γ}
  {δ δ' : Fx} {π : Pred} {γ : I.env Γ} {D : Finset A} {q : LPart A W T.Fml}
  {c d : T.Tr (I.lab l)}

variable (hw : NomSepAlg.W1 A W) (F : CAssn T Γ)
include hw

/-- Tags ignore the token and the frame's assertion. The safety triple
in the full typing rule checks that assertion. -/
theorem EffAtR.frame {f qf : LPart A W T.Fml} (e : EffAtR π L D c q)
    (j : Join q f qf) : EffAtR π (L.star F) D c qf :=
  Proofs.frame hw F e j

theorem CEffReg.frame (h : CEffReg L r P δ) : CEffReg (L.star F) r (P.star F) δ :=
  Proofs.frameReg hw F h

theorem CEffLab.frame (h : CEffLab L t N) : CEffLab (L.star F) t (N.star F) :=
  Proofs.frameLab hw F h

private theorem safety_frame : (safety T μ).Frame := by
  cases μ <;> first | exact scRuns_frame hw | exact scTot_frame hw

theorem Reg.frame (h : Reg μ L r P δ) : Reg μ (L.star F) r (P.star F) δ :=
  ⟨Designated.Ref.SafeRel.ValidReg.frame (safety_frame hw) h.1 F, CEffReg.frame hw F h.2⟩

theorem Lab.frame (h : Lab μ L t N) : Lab μ (L.star F) t (N.star F) :=
  ⟨Designated.Ref.SafeRel.ValidLab.frame (safety_frame hw) h.1 F, CEffLab.frame hw F h.2⟩

end SSA.RunEffects.Reserved
