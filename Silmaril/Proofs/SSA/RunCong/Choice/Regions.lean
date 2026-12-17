module

public import Silmaril.SSA.RunCong.Choice.Defs
public import Silmaril.SSA.RunCong.Choice.Bridge.Thms
public import Silmaril.SSA.RunCong.Choice.Flip.Thms
public import Silmaril.SSA.RunCong.Choice.Scheduler.Thms

/-!
Choice, run refinement, and the region bridge of SC/Conc/LePoolR.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

public section

namespace SSA.Designated

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' u v : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem RunChoice.cValidReg_choice_runs_iff :
    (scRuns T).ValidReg L (CTm.choice r r') P ↔
      (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P := by
  have both (γ : I.env Γ) (q : LPart 𝔸 W T.Fml) (D : Finset 𝔸) :
      Pool.ValidRuns I.Mt T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D ((CTm.choice r r').den γ) q.1 ↔
        Pool.ValidRuns I.Mt T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D (r.den γ) q.1 ∧
        Pool.ValidRuns I.Mt T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D (r'.den γ) q.1 := by
    rw [CTm.den_choice]
    exact I.flipS.validRuns_choice_iff
  constructor
  · intro h
    exact ⟨fun γ q hq D hg hp => ((both γ q D).1 (h γ q hq D hg hp)).1,
      fun γ q hq D hg hp => ((both γ q D).1 (h γ q hq D hg hp)).2⟩
  · exact fun h γ q hq D hg hp => (both γ q D).2 ⟨h.1 γ q hq D hg hp, h.2 γ q hq D hg hp⟩

theorem RunChoice.leR_runs
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P) (h : PoolLeAtR r r' P)
    (γ : I.env Γ) (q : LPart 𝔸 W T.Fml) (hq : q ∈ P.sat γ) (D : Finset 𝔸)
    (hg : supp γ ⊆ D) (hp : supp q.1 ⊆ D) :
    Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  ⟨(hv γ q hq D hg hp).conseq (fun _ => Set.subset_univ _) (fun _ => Set.Subset.rfl),
    (hv' γ q hq D hg hp).conseq (fun _ => Set.subset_univ _) (fun _ => Set.Subset.rfl),
    (h γ q hq D hg hp).1, (h γ q hq D hg hp).2⟩

theorem RunChoice.poolLeAt_choice_left_runs
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hv : (scRuns T).ValidReg L r P) (r' : CTm T Γ ξ l .reg) :
    PoolLeAtR r (CTm.choice r r') P := fun γ q hq D hg hp => by
  have href := refNom_cut_choice r r' γ D q.1.1
  have hv₀ := hv γ q hq D hg hp
  have hs := supports_denD (CTm.choice r r') γ hg
  exact ⟨Pool.ShowsLeS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      T.sem_smul hv₀.sup hs href,
    Pool.ShowsStuckS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      T.sem_smul (Model.mt_not_blocked hnb) hv₀ hs href⟩

theorem RunChoice.poolLeAt_choice_right_runs
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (r : CTm T Γ ξ l .reg) (hv' : (scRuns T).ValidReg L r' P) :
    PoolLeAtR r' (CTm.choice r r') P := fun γ q hq D hg hp => by
  have href := refNom_cut_choice' r r' γ D q.1.1
  have hv₀ := hv' γ q hq D hg hp
  have hs := supports_denD (CTm.choice r r') γ hg
  exact ⟨Pool.ShowsLeS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      T.sem_smul hv₀.sup hs href,
    Pool.ShowsStuckS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      T.sem_smul (Model.mt_not_blocked hnb) hv₀ hs href⟩

theorem RunChoice.poolEqAt_choice_self_runs
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hv : (scRuns T).ValidReg L r P) : PoolEqAtR (CTm.choice r r) r P :=
  AgreeAtRuns.poolEqAt hE hI hW1 hnb (agreeAt_choice_self_runs r P)
    (RunChoice.cValidReg_choice_runs_iff.2 ⟨hv, hv⟩) hv

theorem RunChoice.choice_mono_runs
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P)
    (hu : (scRuns T).ValidReg L u P) (hw : (scRuns T).ValidReg L v P)
    (h₁ : PoolLeAtR r u P) (h₂ : PoolLeAtR r' v P) :
    PoolLeAtR (CTm.choice r r') (CTm.choice u v) P := fun γ q hq D hg hp => by
  have a := RunChoice.leR_runs hv hu h₁ γ q hq D hg hp
  have b := RunChoice.leR_runs hv' hw h₂ γ q hq D hg hp
  have le := Pool.LeR.choice_runs I.flipS hW1 (Model.mt_persAct hL hW1)
    (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul a b
  rw [CTm.den_choice, CTm.den_choice]
  exact ⟨le.shows, le.stuck⟩

theorem RunChoice.poolLeAt_choice_runs_iff
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hL : ∀ a, I.mach.LocalAct a)
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P)
    (hu : (scRuns T).ValidReg L u P) :
    PoolLeAtR (CTm.choice r r') u P ↔ PoolLeAtR r u P ∧ PoolLeAtR r' u P := by
  constructor
  · intro h
    exact ⟨(RunChoice.poolLeAt_choice_left_runs hE hI hW1 hnb hv r').trans h,
      (RunChoice.poolLeAt_choice_right_runs hE hI hW1 hnb r hv').trans h⟩
  · rintro ⟨a, b⟩
    have hh := RunChoice.choice_mono_runs hE hI hW1 hL hv hv' hu hu a b
    exact hh.trans (poolEqAtR_iff_le.1 (RunChoice.poolEqAt_choice_self_runs hE hI hW1 hnb hu)).1

theorem RunChoice.choice_runs
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hL : ∀ a, I.mach.LocalAct a)
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P)
    (h : PoolLeAtR r r' P) : PoolLeAtR (CTm.choice r r') r' P :=
  (RunChoice.poolLeAt_choice_runs_iff hE hI hW1 hnb hL hv hv' hv').2 ⟨h, PoolLeAtR.refl r' P⟩

theorem RunChoice.poolEqAt_choice_runs_iff
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hL : ∀ a, I.mach.LocalAct a)
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P) :
    PoolEqAtR (CTm.choice r r') r' P ↔ PoolLeAtR r r' P := by
  rw [poolEqAtR_iff_le]
  exact ⟨fun h => (RunChoice.poolLeAt_choice_left_runs hE hI hW1 hnb hv r').trans h.1,
    fun h => ⟨RunChoice.choice_runs hE hI hW1 hnb hL hv hv' h,
      RunChoice.poolLeAt_choice_right_runs hE hI hW1 hnb r hv'⟩⟩

end Ref
end SSA.Designated
