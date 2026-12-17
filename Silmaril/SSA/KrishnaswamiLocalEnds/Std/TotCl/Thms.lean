module

public import Silmaril.SSA.KrishnaswamiLocalEnds.Conc.TotClSound.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Std.TotCl.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLocalEnds.Std.TotCl

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Std/TotCl.lean` at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
See the [local termination guide](../../../../../docs/ssa/ssa-v2/krishnaswami-local-ends.md).
-/

public section

namespace SSA.Vf103e7f4

open _root_.SSA.Designated
open _root_.SSA.Designated.Ref hiding CJudg
open _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std hiding eff
open _root_.SSA.Vff77e904.Ref (CJudg poolThreadLawsRuns)
open _root_.SSA.Ref (CRuleD16 scRunsTotClSafety scTotCl)
open _root_.SSA.Vf103e7f4.Ref (satOrderIn_totCl_ofPool)
open _root_.SSA.Vaa55df56.SC.Std (detSoundOrderIn_totCl_std)
open _root_.SSA.Std (Body Fml)
open _root_.SSA.V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open _root_.SSA.Vff77e904.SC.Std (eff eff_actValid poolForkLawsRuns_std poolRoLawsOrder_std)
open _root_.SSA.Std (equivariantD16 noInventD16 localActD16 sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The standard model discharges the order-law obligations at either flag. -/
theorem satOrderIn_totCl_std (b : Bool) :
    SatOrderIn (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) (scTotCl (thr 𝔸)) b :=
  Proofs.SC.Std.satOrderIn_totCl_std b

/-- Joint soundness for the standard model with hereditary total premises.
Supply uniformity at each flag where the rule set enables `fixUnif`. -/
theorem CDerOn.sound_std_totCl
    {R : Bool → CRuleD16 → Prop} (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    j.SemIn (scRunsTotClSafety equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid)
      fun _ => poolEqRuns 𝔸 :=
  Proofs.SC.Std.CDerOn.sound_std_totCl hU h

/-- A total region derivation gives hereditary validity and the effect on the order. -/
theorem CDerOn.regT_std_totCl
    {R : Bool → CRuleD16 → Prop} (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (scTotCl (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  CDerOn.sound_std_totCl hU h

/-- Separating conjunction cannot allocate the same heap address twice. -/
theorem sem_pt_star_pt (l : 𝔸) (v : Val 𝔸) (n : ℕ) :
    (thr 𝔸).sem ⟨.star (.pt l v) (.pt l v), n⟩ = ∅ :=
  Proofs.SC.Std.sem_pt_star_pt l v n

/-- No fitting start exists for the full free lock cell with this invariant. -/
theorem not_hasStart_std (ℓ l : 𝔸) (v : Val 𝔸) (n : ℕ) {X : Type} [Nominal 𝔸 X] (D : Finset 𝔸) :
    ¬ Pool.HasStart (model 𝔸).sig X (thr 𝔸).sem D
      (cell (Heap 𝔸) ℓ (LCell.full false (⟨.star (.pt l v) (.pt l v), n⟩ : Fml 𝔸))) :=
  Vf103e7f4.SC.Pool.not_hasStart_cell (sem_pt_star_pt l v n)

/-- At the no-start cell, bottom is hereditarily valid with an unrestricted return post
and empty stop post. It fails every original total triple. This example is a tree. -/
theorem totCl_bot_no_start_std (ℓ l : 𝔸) (v : Val 𝔸) (n : ℕ) {X : Type} [Nominal 𝔸 X] (x : X)
    {D : Finset 𝔸} (hx : supp x ⊆ D) (lvl : Fml 𝔸 → ℕ) (m : WithTop ℕ) (O : Finset ℕ) :
    SSA.SC.Pool.TotCl (model 𝔸).Mt (thr 𝔸).sem lvl (fun _ _ => Set.univ) (fun _ _ => ∅) D
        (⊥ : Tree (thrSigF 𝔸 (Fml 𝔸) (model 𝔸).sig).R X)
        (cell (Heap 𝔸) ℓ (LCell.full false (⟨.star (.pt l v) (.pt l v), n⟩ : Fml 𝔸))) m O ∧
      ∀ (lvl' : Fml 𝔸 → ℕ) (Q' : PostT 𝔸 (Heap 𝔸) (Fml 𝔸) X) (Sp' : PostP 𝔸 (Heap 𝔸) (Fml 𝔸))
        (m' : WithTop ℕ) (O' : Finset ℕ),
        ¬ (model 𝔸).Mt.SafeDTotRev True (thr 𝔸).sem lvl' Q' Sp' D
          (⊥ : Tree (thrSigF 𝔸 (Fml 𝔸) (model 𝔸).sig).R X)
          (cell (Heap 𝔸) ℓ (LCell.full false (⟨.star (.pt l v) (.pt l v), n⟩ : Fml 𝔸))) m' O' :=
  ⟨Vf103e7f4.SC.Pool.TotCl.bot_of_not_hasStart (not_hasStart_std ℓ l v n D)
      (fun π hπ => by rw [Tree.smul_ret, Pool.supports_iff_supp.2 hx π hπ]) trivial,
    fun _ _ _ _ _ => Vf103e7f4.SC.Pool.not_safeDTot_bot⟩

end SC.Std
end SSA.Vf103e7f4
