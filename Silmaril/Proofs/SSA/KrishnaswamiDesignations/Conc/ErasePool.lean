module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.ErasePool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EraseDen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ErasePool.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

theorem Model.proof_mt_stutters (I : Model 𝔸 𝒟 W) (hW1 : NomSepAlg.W1 𝔸 W) :
    I.Mt.Stutters I.IsGhost where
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

section Out

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem CTm.proof_out_er_of_not_faults (r : CTm T Γ ξ l .reg) (γ : I.env Γ) {w : W}
    (hnf : ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w :=
  Machine.out_eq_of_erases (Model.mt_equivariant hE) (I.proof_mt_stutters hW1)
    ⟨supp γ, Tree.forget_supports (CTm.supports_den r γ)⟩
    ⟨supp (I.cenv ξ γ), ETm.supports_den r.er (I.cenv ξ γ)⟩ (CTm.den_er_reg r γ) hnf

variable [Nonempty T.Fml]

theorem CTm.proof_out_er (r : CTm T Γ ξ l .reg) (γ : I.env Γ) {D : Finset 𝔸} {h g w : W}
    (hs : Pool.SafeRetRev I.Mt T.sem D (r.den γ) ((h, emp) : Part 𝔸 W T.Fml)) (hh : supp h ⊆ D)
    (hj : Join h g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w :=
  have hnf := Pool.safeD_not_faultsRev (Model.mt_equivariant hE) hW1 hs hh hj
  have h := CTm.proof_out_er_of_not_faults hE hW1 r γ hnf
  ⟨h.1, hnf, h.2⟩

theorem _root_.SSA.Designated.SC.CValidReg.proof_out_er {r : CTm T Γ ξ l .reg} (hv : CValidReg L r P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w := by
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
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {μ : Mode} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w := by
  have hs := (CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hR hR' h).1
  cases μ with
  | part => exact CValidReg.proof_out_er hE hW1 hs γ hp hj
  | tot => exact CValidReg.proof_out_er hE hW1 (CValidRegT.forget hs) γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

theorem CDerOn.proof_out_er (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} {μ : Mode} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w := by
  have hs := CDerOn.safe_any hE hI hW1 hL hSg h𝓔 hAx h
  cases μ with
  | part => exact CValidReg.proof_out_er hE hW1 hs γ hp hj
  | tot => exact CValidReg.proof_out_er hE hW1 (CValidRegT.forget hs) γ hp hj

end Der

end Ref

end SSA.Designated
