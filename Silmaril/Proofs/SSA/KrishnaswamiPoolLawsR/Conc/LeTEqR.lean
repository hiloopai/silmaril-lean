module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRTEq.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LeTEqR.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {R : FmlIn T Γ} {a b : CTm T (.base T.lck :: Γ) ξ.c l .reg}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hnb hL

theorem proof_poolLeAtR_newlock_choice (hv : CValidReg L (.newlock R a) P)
    (hv' : CValidReg L (.newlock R (CTm.choice a b)) P) :
    PoolLeAtR (.newlock R a) (.newlock R (CTm.choice a b)) P := fun γ q hq D hD hqD => by
  have s := safeD_univ (hv γ q hq D hD hqD)
  have s' := safeD_univ (hv' γ q hq D hD hqD)
  rw [CTm.den_newlock] at s s' ⊢
  rw [CTm.den_newlock]
  have le := Pool.LeR.thr hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ _ => subset_rfl) s s'
    fun ℓ m G' p' hg => by
      have g := ((s.unfold.gives hW1 hqD hg).1).conseq (Q' := fun _ => Set.univ) (fun _ _ _ => trivial) fun _ => subset_rfl
      have g' := ((s'.unfold.gives hW1 hqD hg).1).conseq (Q' := fun _ => Set.univ) (fun _ _ _ => trivial)
        fun _ => subset_rfl
      have hm : ∀ D₁ D₂ : Finset 𝔸, D₁ ⊆ D₂ →
          m.stop T.sem (fun _ => (∅ : Set (Part 𝔸 W T.Fml))) D₁ ⊆ m.stop T.sem (fun _ => ∅) D₂ :=
        fun _ _ h => EndMode.stop_mono T.sem (fun _ _ _ => subset_rfl) m h
      exact Pool.LeR.of_leS hm
        ⟨g, g', Pool.ShowsLeS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
          T.sem_smul g.supports g'.supports (refNom_cut_choice a b _ G' p'.1)⟩
        (Pool.ShowsStuckS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
          T.sem_smul (Model.mt_not_blocked hnb) (g.validRuns (fun _ _ _ => subset_rfl) hm)
          g'.supports (refNom_cut_choice a b _ G' p'.1))
  exact ⟨le.shows, le.stuck⟩

end Ref

end SSA.Designated
