module

public import Silmaril.SSA.KrishnaswamiLocalEnds.Conc.TotClSound.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Std.TotCl.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Std/TotCl.lean` at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
See the [local termination guide](../../../../../docs/ssa/ssa-v2/krishnaswami-local-ends.md).
-/

public section

namespace SSA.Vf103e7f4.Proofs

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

theorem satOrderIn_totCl_std (b : Bool) :
    SatOrderIn (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) (scTotCl (thr 𝔸)) b :=
  satOrderIn_totCl_ofPool equivariantD16 noInventD16 Heap.w1 localActD16 not_blocked
    (poolThreadLawsRuns equivariantD16 Heap.w1 poolForkLawsRuns_std) poolRoLawsOrder_std
    SSA.SC.Std.poolRoLawsTrees_std (V4b3f8f5b.SC.Std.poolInnerLawsRuns_std 𝔸) b

theorem CDerOn.sound_std_totCl
    {R : Bool → CRuleD16 → Prop} (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    j.SemIn (scRunsTotClSafety equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid)
      fun _ => poolEqRuns 𝔸 :=
  Vaa55df56.Ref.CDerOn.soundIn_totCl _ equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (eff_actValid 𝔸) not_blocked (fun b _ => satOrderIn_totCl_std b)
    (fun _ _ => EqSemRuns.pool_inOrder equivariantD16 noInventD16 Heap.w1 localActD16)
    (fun _ _ => detSoundOrderIn_totCl_std) hU
    (fun _ _ => EqSemRuns.pool_unifN _ equivariantD16 noInventD16 Heap.w1 localActD16) h

theorem sem_pt_star_pt (l : 𝔸) (v : Val 𝔸) (n : ℕ) :
    (thr 𝔸).sem ⟨.star (.pt l v) (.pt l v), n⟩ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨p₁, p₂, h1, h2, hj⟩ := Body.mem_sem_star.1 hp
  obtain rfl := Body.mem_sem_pt.1 h1
  obtain rfl := Body.mem_sem_pt.1 h2
  have hd : Disjoint (Heap.single l v).dom (Heap.single l v).dom := (Heap.join_iff.1 hj.1).1
  rw [Heap.single_dom, Finset.disjoint_singleton] at hd
  exact hd rfl

end SC.Std
end SSA.Vf103e7f4.Proofs
