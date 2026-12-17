module

public import Silmaril.SSA.KrishnaswamiStartedSC.Conc.TotClSound.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClSafety.Thms
public import Silmaril.SSA.KrishnaswamiTotalMode.SC.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Std/TotCl.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded SC guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-sc.md).

Standard soundness, the earlier route via level validity and a
no-start example at a free lock with an impossible invariant.
-/

public section

namespace SSA.V933cfb5a.SC.Std

export SSA.Designated.SC.Std (thr specs ax poolEqRuns)
export SSA.Vff77e904.SC.Std (eff)

open Designated Designated.Ref Designated.SC
open Designated.SC.Std (model specs_valid not_blocked)
open SSA.Ref (CRuleD16)
open SSA.Std (equivariantD16 noInventD16 localActD16 sigD16 Fml)
open Nom SepAlg
open scoped Pointwise ProdAlg

open V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open Vff77e904.Ref (poolThreadLawsRuns)
open Vff77e904.SC.Std (poolForkLawsRuns_std poolRoLawsOrder_std)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The standard pool satisfies determinism at guarded hereditary validity. -/
theorem detSoundOrderIn_totCl_std : DetSoundOrderIn (poolEqRuns 𝔸) (Ref.scTotCl (thr 𝔸)) :=
  V933cfb5a.SC.EqSemRuns.pool_detSoundOrderIn_totCl
    equivariantD16 noInventD16 Heap.w1 localActD16 not_blocked

/-- The thread, read-only and inner laws supply both flags of the standard law table. -/
theorem satOrderIn_totCl_std (b : Bool) :
    SatOrderIn (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) (Ref.scTotCl (thr 𝔸)) b :=
  Ref.satOrderIn_totCl_ofPool equivariantD16 noInventD16 Heap.w1 localActD16 not_blocked
    (poolThreadLawsRuns equivariantD16 Heap.w1 poolForkLawsRuns_std) poolRoLawsOrder_std
    SSA.SC.Std.poolRoLawsTrees_std (V4b3f8f5b.SC.Std.poolInnerLawsRuns_std 𝔸) b

namespace CDerOn

export SSA.TotalMode.SC.Std.CDerOn (sound_std_lvl)

variable {R : Bool → CRuleD16 → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
include hU

/-- Standard total region soundness followed by inclusion in hereditary validity. -/
theorem totCl_std {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R
      (.reg .tot L r P ε)) :
    (Ref.scTotCl (thr 𝔸)).ValidReg L r P :=
  V5f8fd950.Ref.scTotCl_validReg_cl (sound_std_lvl hU h).1

/-- Standard total label soundness followed by the same inclusion. -/
theorem totCl_std_lab {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ ξ l (.lab k)}
    {M : LTyR (thr 𝔸).parts Γ k}
    (h : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R
      (.lab .tot L t M)) :
    (Ref.scTotCl (thr 𝔸)).ValidLab L t M :=
  V5f8fd950.Ref.scTotCl_validLab_cl (sound_std_lvl hU h).1

/-- The standard model supplies the hereditary laws and determinism. Full
uniformity is required at each flag where the rule set enables `fixUnif`. -/
theorem sound_std {j : Ref.CJudg (thr 𝔸) (eff 𝔸)}
    (h : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    Ref.CJudg.Sem (fun _ => poolEqRuns 𝔸) j :=
  Ref.CDerOn.sem_pool equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (Vff77e904.SC.Std.eff_actValid 𝔸) not_blocked (fun b _ => satOrderIn_totCl_std b) hU h

/-- The default result for a total standard region also includes its effect clause. -/
theorem regT_std {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (Ref.scTotCl (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  sound_std hU h

end CDerOn

open Vf103e7f4.SC.Std (not_hasStart_std)
open Designated.SC.Std

/-- At the no-start cell, bottom is hereditarily valid with an unrestricted return post
and empty stop post. It fails every original total triple. This example is a tree. -/
theorem totCl_bot_no_start_std (ℓ l : 𝔸) (v : Val 𝔸) (n : ℕ) {X : Type} [Nominal 𝔸 X] (x : X)
    {D : Finset 𝔸} (hx : supp x ⊆ D) (lvl : Fml 𝔸 → ℕ) (m : WithTop ℕ) (O : Finset ℕ) :
    V5f8fd950.SC.Pool.TotCl (model 𝔸).Mt (thr 𝔸).sem lvl (fun _ _ => Set.univ) (fun _ _ => ∅) D
        (⊥ : Tree (thrSigF 𝔸 (Fml 𝔸) (model 𝔸).sig).R X)
        (cell (Heap 𝔸) ℓ (LCell.full false (⟨.star (.pt l v) (.pt l v), n⟩ : Fml 𝔸))) m O ∧
      ∀ (lvl' : Fml 𝔸 → ℕ) (Q' : PostT 𝔸 (Heap 𝔸) (Fml 𝔸) X) (Sp' : PostP 𝔸 (Heap 𝔸) (Fml 𝔸))
        (m' : WithTop ℕ) (O' : Finset ℕ),
        ¬ (model 𝔸).Mt.SafeDTotRev True (thr 𝔸).sem lvl' Q' Sp' D
          (⊥ : Tree (thrSigF 𝔸 (Fml 𝔸) (model 𝔸).sig).R X)
          (cell (Heap 𝔸) ℓ (LCell.full false (⟨.star (.pt l v) (.pt l v), n⟩ : Fml 𝔸))) m' O' :=
  ⟨V5f8fd950.SC.Pool.TotCl.bot_of_not_hasStart (not_hasStart_std ℓ l v n D)
      (fun π hπ => by rw [Tree.smul_ret, Pool.supports_iff_supp.2 hx π hπ]) trivial,
    fun _ _ _ _ _ => Vf103e7f4.SC.Pool.not_safeDTot_bot⟩

end SSA.V933cfb5a.SC.Std
