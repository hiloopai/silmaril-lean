module

public import Silmaril.SSA.RunEffects.Sequence.Thms
public import Silmaril.SSA.RunEffects.Typing.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawsRuns.Thms
import Silmaril.Proofs.SSA.RunEffects.Stoup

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

theorem Lab.stoup (L : LTyR T.parts Γ l) : Lab .part (ξ := ξ) L .stoup L :=
  ⟨Designated.Ref.SafeRel.ValidLab.stoup scRuns_ret L,
    fun _ _ _ hp _ hq _ hd _ => At.ret (Finset.subset_union_right.trans hd) hq hp⟩

theorem Lab.app {B : S.Ty} {P : CAssn T (B :: Γ)} {φ : Fx}
    {t : CTm T Γ ξ l (.lab (.arr B))} (h : Lab .part L t (.arr B P φ))
    (v : Tm S .pure ξ.ctx B) : Reg .part L (.app t v) (P.subst v.lg) φ :=
  Proofs.app h v

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

/-- Apply a label to a read-only region, preserving the requested predicates. -/
theorem Reg.slet_ro {P : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ k .reg}
    {t : CTm T Γ ξ l (.lab k)} (ht : Lab .part L t N) (hr : Reg .part N r P δ) (ro : δ.ro) :
    Reg .part L (.slet t r) P δ :=
  ⟨Designated.Ref.SafeRel.ValidReg.slet (scRuns_seq he hw hi hl) ht.1 hr.1,
    fun π hp γ q hq D hd hk => Proofs.bind_ro_label he hi hw hl hd hk
      (hr.2 .ro ro γ q hq D hd hk) (hr.2 π hp γ q hq D hd hk) ht.2⟩

/-- The same rule for labels with read-only input at every entry. -/
theorem Lab.slet_ro {j : S.LTy} {K : LTyR T.parts Γ j} {s : CTm T Γ ξ k (.lab j)}
    {t : CTm T Γ ξ l (.lab k)} (ht : Lab .part L t N) (hs : Lab .part N s K)
    (ro : ∀ e, (K.fx e).ro) : Lab .part L (.slet t s) K :=
  ⟨Designated.Ref.SafeRel.ValidLab.slet (scRuns_seq he hw hi hl) ht.1 hs.1,
    fun π γ e hp q hq D hd hk => Proofs.bind_ro_label he hi hw hl (Finset.subset_union_left.trans hd) hk
      (hs.2 .ro γ e (ro e) q hq D hd hk) (hs.2 π γ e hp q hq D hd hk) ht.2⟩

end SSA.RunEffects
