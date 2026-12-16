module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqCtx.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
  {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
  {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

section Exits

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem TEqAtD16.proof_showsFin {r r' : CTmD16 T Γ l .reg} (h : TEqAtD16 L r r' P) {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D (r.den γ) (r'.den γ) q.1 ∧
      Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D (r'.den γ) (r.den γ) q.1 :=
  poolBridgeTFinD16 T hL hE hI hW1 (h.teq_univ hq hD hqD)

variable [Nonempty T.Fml]

theorem TEqAtD16.proof_exits_eq {r r' : CTmD16 T Γ l .reg} (h : TEqAtD16 L r r' P) (γ : I.env Γ)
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
  have s := safeD_univD16 (h.valid_left γ _ hp _ hγ hq)
  have s' := safeD_univD16 (h.valid_right γ _ hp _ hγ hq)
  obtain ⟨h1, h2⟩ := h.proof_showsFin hE hI hW1 hL hp hγ hq
  exact Pool.exitsTo_closed_of_showsFinRev (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
    s s' h1 h2 hh hg hj

end Exits

section CtxExits

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

variable
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidRegD16 L s P → CValidRegD16 L s' P → TEqAtD16 L s s' P)

include hAx

theorem CCtxDerD16.proof_out_eq_of_eq_thr {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {r r' : CTmD16 T Γ' l' .reg}
    (he : CDerOnD16 Sg 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtxD16 T Γ' l' Γ l .reg}
    (hC : CCtxDerD16 Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w := by
  have h : CEqRegD16 (EqSemD16.pool T hE hI hW1 hL) L (C.plug r) (C.plug r') P :=
    CCtxDerD16.sound_of hE hI hW1 hL hSg (fun _ hj => CDerOnD16.safe_any hE hI hW1 hL hSg hAx hj) _
      (CDerOnD16.eq_sound_pool_thr hE hI hW1 hL hSg hAx hLaw hDet hU (j := .reg L' r r' P') he)
      hC
  obtain ⟨h1, h2, h3⟩ := (ceqReg_pool_iffD16 hE hI hW1 hL).1 h
  exact PoolEqAtD16.out_eq hE hI hW1 h1 h2 h3 γ hp hj

end CtxExits

end Ref

end SSA
