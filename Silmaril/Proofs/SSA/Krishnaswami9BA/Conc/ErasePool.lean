module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EraseDen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ErasePool.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem proof_withGhostT_ghost_nonempty {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ} {w : W}
    {O : Set (Res 𝔸 (GKind.Ret 𝔸 El γ × W))}
    (h : (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) w = some O) :
    O.Nonempty := by
  have hT : TStepD16 𝔸 S₀ El W ⟨.inr γ, 𝓟⟩ :=
    only_mem (M := M₀.withGhost El) (w := w) (by
      show (M₀.withGhostTD16 El).step _ w ≠ none
      rw [h]
      exact Option.some_ne_none O)
  have h' : (M₀.withGhost El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) w = some O :=
    (only_step_of (M := M₀.withGhost El) hT w).symm.trans h
  cases γ with
  | inhale s => exact hT.elim
  | exhale s => exact hT.elim
  | new => exact hT.elim
  | observe s =>
    have hO : observeSet (A := El s) 𝓟 w = O := orFault_eq_some h'
    have hne : orFault (observeSet (A := El s) 𝓟 w) ≠ none := fun e =>
      Option.some_ne_none O (h'.symm.trans e)
    exact hO ▸ orFault_ne_none hne

end Machine

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

theorem ModelD16.proof_mt_stutters (I : ModelD16 𝔸 S W) (hW1 : NomSepAlg.W1 𝔸 W) :
    I.Mt.Stutters I.IsGhost where
  same := fun k v w B b w' hk h => by
    rcases k with k | γ
    · exact hk.elim
    · exact Machine.withGhostT_actStep_ghost hW1 h
  some := fun k v w hk hne => by
    rcases k with k | γ
    · exact hk.elim
    · obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨o, ho⟩ := Machine.proof_withGhostT_ghost_nonempty hO
      obtain ⟨b, rfl⟩ := Machine.withGhostT_ghost_mem hW1 hO ho
      exact ⟨b, O, hO, ho, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

section Out

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem CTm9BA.proof_out_er_of_not_faults (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) {w : W}
    (hnf : ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w :=
  Machine.out_eq_of_erases (ModelD16.mt_equivariant hE) (I.proof_mt_stutters hW1)
    ⟨supp γ, Tree.forget_supports (CTm9BA.supports_den r γ)⟩
    ⟨supp (I.cenv ξ γ), ETm.supports_den r.er (I.cenv ξ γ)⟩ (CTm9BA.den_er_reg r γ) hnf

variable [Nonempty T.Fml]

theorem CTm9BA.proof_out_er (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) {D : Finset 𝔸} {h g w : W}
    (hs : Pool.SafeRetRev I.Mt T.sem D (r.den γ) ((h, emp) : Part 𝔸 W T.Fml)) (hh : supp h ⊆ D)
    (hj : Join h g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w :=
  have hnf := Pool.safeD_not_faultsRev (ModelD16.mt_equivariant hE) hW1 hs hh hj
  have h := CTm9BA.proof_out_er_of_not_faults hE hW1 r γ hnf
  ⟨h.1, hnf, h.2⟩

theorem CValidReg9BA.proof_out_er {r : CTm9BA T Γ ξ l .reg} (hv : CValidReg9BA L r P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w := by
  have hq : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ supp γ ∪ supp h₀ := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact Finset.subset_union_right
  exact CTm9BA.proof_out_er hE hW1 r γ (safeD_univD16 (hv γ _ hp _ Finset.subset_union_left hq))
    Finset.subset_union_right hj

end Out

section Der

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

theorem CDerOn9BA.proof_out_er_noEqEffect {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {μ : Mode} {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w := by
  have hs := (CDerOn9BA.valid_std hE hI hW1 hL hSg hR hR' h).1
  cases μ with
  | part => exact CValidReg9BA.proof_out_er hE hW1 hs γ hp hj
  | tot => exact CValidReg9BA.proof_out_er hE hW1 (CValidRegT9BA.forget hs) γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

theorem CDerOn9BA.proof_out_er {R : Bool → CRuleD16 → Prop} {μ : Mode} {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w := by
  have hs := CDerOn9BA.safe_any hE hI hW1 hL hSg hAx h
  cases μ with
  | part => exact CValidReg9BA.proof_out_er hE hW1 hs γ hp hj
  | tot => exact CValidReg9BA.proof_out_er hE hW1 (CValidRegT9BA.forget hs) γ hp hj

end Der

end Ref

end SSA
