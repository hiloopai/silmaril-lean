module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqEff.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolBridgeFin.Thms
public import Silmaril.SSA.Krishnaswami.Conc.CtxSound.Thms
public import Silmaril.SSA.Krishnaswami.Thread.ShowsFinClosed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqCtx.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

theorem TEqAt.proof_teq_univ {r r' : CTm T Γ l .reg} (h : TEqAt L r r' P) {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    I.Mt.TEq T.sem (fun _ => Set.univ) (fun _ => ∅) D (r.den γ) (r'.den γ) q.1 :=
  (h γ q hq D hD hqD).weaken subset_rfl (fun _ _ _ _ _ => trivial) fun _ _ _ => subset_rfl

section Exits

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem TEqAt.proof_showsFin {r r' : CTm T Γ l .reg} (h : TEqAt L r r' P) {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D (r.den γ) (r'.den γ) q.1 ∧
      Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D (r'.den γ) (r.den γ) q.1 :=
  poolBridgeTFin T hL hE hI hW1 (h.proof_teq_univ hq hD hqD)

variable [Nonempty T.Fml]

theorem TEqAt.proof_exits_eq {r r' : CTm T Γ l .reg} (h : TEqAt L r r' P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget (r.den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget (r'.den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r'.den γ)))) w := by
  obtain ⟨D, hD⟩ : ∃ D : Finset 𝔸, D = supp γ ∪ supp h₀ ∪ supp g := ⟨_, rfl⟩
  have hγ : supp γ ⊆ D := hD ▸ Finset.subset_union_left.trans Finset.subset_union_left
  have hh : supp h₀ ⊆ D := hD ▸ Finset.subset_union_right.trans Finset.subset_union_left
  have hg : supp g ⊆ D := hD ▸ Finset.subset_union_right
  have hq : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ D := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact hh
  have s := safeD_univ (h.valid_left γ _ hp _ hγ hq)
  have s' := safeD_univ (h.valid_right γ _ hp _ hγ hq)
  obtain ⟨h1, h2⟩ := h.proof_showsFin hE hI hW1 hL hp hγ hq
  exact Pool.exitsTo_closed_of_showsFin (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    s s' h1 h2 hh hg hj

theorem TEqAt.proof_out_eq_of_depth {r r' : CTm T Γ l .reg} (h : TEqAt L r r' P) (γ : I.env Γ)
    {k : ℕ} (hk : Tree.trunc k (r.den γ) = r.den γ) (hk' : Tree.trunc k (r'.den γ) = r'.den γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (r'.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w := by
  obtain ⟨D, hD⟩ : ∃ D : Finset 𝔸, D = supp γ ∪ supp h₀ ∪ supp g := ⟨_, rfl⟩
  have hγ : supp γ ⊆ D := hD ▸ Finset.subset_union_left.trans Finset.subset_union_left
  have hh : supp h₀ ⊆ D := hD ▸ Finset.subset_union_right.trans Finset.subset_union_left
  have hg : supp g ⊆ D := hD ▸ Finset.subset_union_right
  have hq : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ D := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact hh
  exact Pool.Equiv.out_closed (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    (poolBridgeT_of_depth T hL hE hI hW1 hk hk' (h.proof_teq_univ hp hγ hq)) hh hg hj

end Exits

section Ctx

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hLP hSg

theorem CCtxDer.proof_teqAt_of {R : CRule → Prop} (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    {r r' : CTm T Γ' l' .reg} (he : TEqAt L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) : TEqAt L (C.plug r) (C.plug r') P :=
  (ceqReg_ofTEq_iff_teqAt hE hI hW1 hLP).1
    (CCtxDer.sound_of hE hI hW1 hL hSg hV _ ((ceqReg_ofTEq_iff_teqAt hE hI hW1 hLP).2 he) hC)

variable (hW2 : NomSepAlg.W2 𝔸 W)

include hW2

variable
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

theorem CCtxDer.proof_teqAt_plug {R : CRule → Prop} {r r' : CTm T Γ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) : TEqAt L (C.plug r) (C.plug r') P :=
  CCtxDer.proof_teqAt_of hE hI hW1 hL hLP hSg
    (fun _ hj => (CDer.valid_std hE hI hW1 hW2 hL hSg (EqSem.ofTEq T hE hI hW1 hLP)
      (sat_ofTEq_inner hE hI hW1 hL hLP hW2 hAx) (keepsEff_ofTEq hE hI hW1 hL hLP)
      hj.toCDer).1) he hC

end Ctx

end Ref

end SSA
