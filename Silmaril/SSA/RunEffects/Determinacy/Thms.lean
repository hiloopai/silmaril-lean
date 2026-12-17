module

public import Silmaril.SSA.RunEffects.Bounds.Thms
public import Silmaril.SSA.Refinement.DeterministicPools.RunEffects.Thms
public import Silmaril.SSA.RunEffects.Typing.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms
import Silmaril.Proofs.SSA.RunEffects.Determinacy

/-! Determinacy below a total program of Neel Krishnaswami's *ssa-v2*,
decision 71. The deterministic bound itself need not be assumed total. -/

public section

namespace SSA.RunEffects

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant) (hi : M.NoInvent)
  (hp : ∀ a, M.PersAct a) (h0 : ∀ a w, M.step a w ≠ some ∅)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hw hs in
/-- A supported persistent deterministic machine tree supplies its own run domain. -/
theorem Det.base {b : Tree S.R X} (hb : Supports (↑D : Set A) b)
    (pers : Machine.Acts M.PersAct b) (det : M.Det b {p.1}) :
    Det M sem (fun _ => ∅) D b.thrF p :=
  let nf := (det _ rfl _ _ (SepAlg.join_emp p.1)).1
  ⟨b, hb, det, .refl ((Refinement.RunOrder.childStops_iff hw hs (Tree.childStops_thrF b)).mpr
    (DeterministicPools.domain hw pers hb nf))⟩

include hw hs in
theorem Det.frame {f pf : Part A W F} (h : Det M sem (fun _ => ∅) D c p) (hj : SepAlg.Join p f pf) :
    Det M sem (fun _ => ∅) D c pf :=
  let ⟨b, hb, det, le⟩ := h
  ⟨b, hb, Machine.psiDet_frame (D := D) det hj.1, Refinement.RunOrder.frame hw hs le hj⟩

include hw he hi hp h0 hs

theorem Det.rigid (det : Det M sem Sp D d p) (total : NoFault.RunTotal M sem Set.univ Sp D d p)
    (le : LeR M sem Sp D c d p) : EquivR M sem Sp D c d p :=
  Proofs.rigid hw he hi hp h0 hs det total le

end SSA.RunEffects

namespace SSA.RunEffects

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L L' : LTyR T.parts Γ l} {P : CAssn T Γ} {δ : Fx} {r r' : CTm T Γ ξ l .reg}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (h0 : ∀ a w, I.mach.step a w ≠ some ∅) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw h0 hl

/-- Reverse one-way refinement using the upper judgement's deterministic effect.
Open-run totality excludes autonomous divergence and joint deadlock at all observer endpoints. -/
theorem RegLe.reverse (le : RegLe r r' P) (eff : EffReg L r' P δ) (det : δ.det)
    (total : ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
      Refinement.NoFault.RunTotal I.Mt T.sem Set.univ (fun _ => ∅) D (r'.den γ) q.1) :
    RegLe r' r P :=
  fun γ q hq D hd hk => (Det.rigid hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    (Model.mt_persAct hl hw) (Model.mt_not_blocked h0) T.sem_smul
    (eff .det det γ q hq D hd hk).1 (total γ q hq D hd hk) (le γ q hq D hd hk)).2

/-- The choice equation already supplies both endpoint triples of the historical equality. -/
theorem eq_of_choice_det (eq : CEqReg (EqSem.poolR T he hi hw hl) L (CTm.choice r r') r' P)
    (eff : EffReg L' r' P δ) (det : δ.det)
    (total : ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
      Refinement.NoFault.RunTotal I.Mt T.sem Set.univ (fun _ => ∅) D (r'.den γ) q.1) :
    CEqReg (EqSem.poolR T he hi hw hl) L r r' P :=
  let ⟨v, v', le⟩ := (ceqReg_poolR_le_iff' he hi hw h0 hl).mp eq
  (ceqReg_poolR_iff_le he hi hw h0 hl).mpr ⟨eq, (ceqReg_poolR_le_iff' he hi hw h0 hl).mpr
    ⟨v', v, RegLe.reverse he hi hw h0 hl le eff det total⟩⟩

end SSA.RunEffects
