module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ErasePool.Thms
public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.EraseDen.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ErasePool.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

section Out

theorem Model.proof_mt_stutters (I : Model 𝔸 𝒟 W) (hW1 : NomSepAlg.W1 𝔸 W) :
    I.Mt.Stutters I.toInterpretation.IsGhost where
  same := fun k v w B b w' hk h => by
    rcases k with k | γ
    · exact hk.elim
    · exact Machine.withGhostT_actStep_ghost hW1 h
  some := fun k v w hk hne => by
    rcases k with k | γ
    · exact hk.elim
    · obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨o, ho⟩ := Machine.withGhostT_ghost_nonempty hO
      obtain ⟨b, rfl⟩ := Machine.withGhostT_ghost_mem hW1 hO ho
      exact ⟨b, O, hO, ho, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem CTm.proof_out_er_of_not_faults (r : CTm T Γ ξ l .reg) (γ : I.env Γ) {w : W}
    (hnf : ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.erased.tree T (I.cenv ξ γ)))) w :=
  Machine.out_eq_of_erases (Model.mt_equivariant hE) (Model.proof_mt_stutters I hW1)
    ⟨supp γ, Tree.forget_supports (CTm.supports_den r γ)⟩
    ⟨supp (I.cenv ξ γ), Designated.ETm.supports_tree (T := T) r.erased (I.cenv ξ γ)⟩ (Designated.Ref.CTm.den_erased_reg r γ) hnf

variable [Nonempty T.Fml]

theorem CTm.proof_out_er (r : CTm T Γ ξ l .reg) (γ : I.env Γ) {D : Finset 𝔸} {h g w : W}
    (hs : SSA.Pool.SafeRetRev I.Mt T.sem D (r.den γ) ((h, emp) : Part 𝔸 W T.Fml)) (hh : supp h ⊆ D)
    (hj : Join h g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.erased.tree T (I.cenv ξ γ)))) w :=
  have hnf := ClosedRuns.SC.Pool.safeD_not_faults (Model.mt_equivariant hE) hW1 hs hh hj
  have h := CTm.proof_out_er_of_not_faults hE hW1 r γ hnf
  ⟨h.1, hnf, h.2⟩

theorem _root_.SSA.Vff77e904.SC.CValidReg.proof_out_er {r : CTm T Γ ξ l .reg} (hv : CValidReg L r P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.erased.tree T (I.cenv ξ γ)))) w := by
  have hq : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ supp γ ∪ supp h₀ := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact Finset.subset_union_right
  exact CTm.proof_out_er hE hW1 r γ (safeD_univ (hv γ _ hp _ Finset.subset_union_left hq))
    Finset.subset_union_right hj

end Out

section Der

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

theorem CDerOn.proof_out_er_noEqEffect (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {μ : Mode} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.erased.tree T (I.cenv ξ γ)))) w := by
  have hs := (CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hA1 hR hR' h).1
  cases μ with
  | part => exact SC.CValidReg.proof_out_er hE hW1 hs γ hp hj
  | tot => exact SC.CValidReg.proof_out_er hE hW1 (CValidRegT.forget hs) γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

theorem CDerOn.proof_out_er (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {μ : Mode}
    {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.erased.tree T (I.cenv ξ γ)))) w := by
  have hs := CDerOn.safe_any hE hI hW1 hL hSg h𝓔 hAx hA1 h
  cases μ with
  | part => exact SC.CValidReg.proof_out_er hE hW1 hs γ hp hj
  | tot => exact SC.CValidReg.proof_out_er hE hW1 (CValidRegT.forget hs) γ hp hj

end Der

end Ref

end SSA.Vff77e904
