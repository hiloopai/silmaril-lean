module

public import Silmaril.SSA.RunEffects.Sequence.Thms
public import Silmaril.SSA.RunEffects.Typing.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawsRuns.Thms

/-! Typing jumps and stoup substitution in Neel Krishnaswami's calculus
when read-only bounds and label predicates are checked on runs. -/

public section

namespace SSA.RunEffects

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}

theorem Proofs.app {B : S.Ty} {P : CAssn T (B :: Γ)} {φ : Fx}
    {t : CTm T Γ ξ l (.lab (.arr B))} (h : Lab .part L t (.arr B P φ))
    (v : Tm S .pure ξ.ctx B) : Reg .part L (.app t v) (P.subst v.lg) φ := by
  refine ⟨Designated.Ref.SafeRel.ValidReg.app h.1 v, fun π hp γ q hq D hd hk => ?_⟩
  change q ∈ P.sat (γ, T.parts.val v.lg γ) at hq
  rw [T.val_eq] at hq
  exact h.2 π γ (I.val v.lg γ) hp q hq D (Finset.union_subset hd ((supp_val (I := I.toInterpretation) v.lg γ).trans hd)) hk

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

theorem Proofs.bind_ro_label {π : Pred} {γ : I.env Γ} {q : LPart A W T.Fml} {D : Finset A}
    {c : T.Tr (I.lab k)} {t : CTm T Γ ξ l (.lab k)} (hd : supp γ ⊆ D) (hq : supp q.1 ⊆ D)
    (ro : At .ro N γ D c q) (eff : At π N γ D c q) (cont : EffLab L t N) :
    At π L γ D (c.bind (t.den γ)) q := by
  apply Holds.bind_ro hw (Model.mt_equivariant he) T.sem_smul (Model.mt_persAct hl hw)
    (Model.mt_noInvent hi hw) ((t.funSupports_den γ).mono (Finset.coe_subset.mpr hd)) ro.1 eff.2
  rintro x hx ⟨⟨O, hO⟩, tag⟩
  have h := cont π γ x tag (q.1,q.2.set O) hO D
    (Finset.union_subset hd (supp_subset (Tree.supports_of_ret hx))) hq
  rw [← postD_set L γ q.2 O]
  exact h

end SSA.RunEffects
