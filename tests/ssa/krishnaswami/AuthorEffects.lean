module

import Silmaril.SSA.KrishnaswamiRunEffects.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.Std.Example.Thms
import Silmaril.SSA.Refinement.UniformSwap.Example.Thms

/-! Use Neel Krishnaswami's run predicates, derivation rule and label
subsumption in the standard heap. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

namespace SSA

open Designated Designated.Ref Designated.SC.Std Nom Pool
open scoped ProdAlg

-- The author’s write changes the cell from 0 to 1. Its derivation
-- promises determinacy and nonblocking. It does not promise read-only.
open SSA.Std (SBase eff1c9BA) in
example :
    let L := LTyR.arr .unit ((Designated.Ref.obsA (thr ℕ) [.unit, Ty.base SBase.loc] 0 ∅).star
      (cellF .z 1).wk.assn) Fx.one
    let P := (Designated.Ref.obsA (thr ℕ) [Ty.base SBase.loc] 0 ∅).star (cellF .z 0).assn
    SSA.SC.CEffRegR L child1 P Fx.detNb := by
  intro L P
  have h := SSA.SC.Std.CDerOn.effR_std (fun e => e.1 rfl) (fun e => e.2 rfl)
    (SSA.RunOrder.SC.Std.child1_der (𝔸 := ℕ) (Ax := fun _ _ _ _ => False) .part)
  exact SSA.SC.CEffRegR.subEff (δ := eff1c9BA) h
    (Fx.le_iff.mpr fun π tag => Fx.has_both.mpr ⟨tag, Fx.has_one π⟩)

open RunEffects.Example in
example (x : ℚ) (hx : 0 < x) (hu : x ≤ 1) :
    SSA.SC.CEffRegR (after (A := ℕ) x hx hu) takeLock (before x hx hu) Fx.nbOnly ↔ x = 1 :=
  RunEffects.Reserved.Example.author_nb_iff x hx hu

-- Under I0, validate the destination separately when adding an nb tag.
example {Γ : Ctx SSA.Std.sigD16} {l : SSA.Std.sigD16.LTy} (L : LTyR (thr ℕ).parts Γ l)
    (c : (thr ℕ).Tr ((model ℕ).lab l)) (q : LPart ℕ (Heap ℕ) (thr ℕ).Fml)
    (D : Finset ℕ) (tag : SSA.SC.ExitsAt .nb L D c q) (h : SSA.SC.EffAtR .det L D c q) :
    SSA.SC.EffAtR .nb L D c q :=
  ⟨tag, RunEffects.Reserved.nb_of_author_det Heap.w1 (Model.mt_equivariant SSA.Std.equivariantD16)
    mt_not_blocked (thr ℕ).sem_smul tag.sup h.2⟩

-- All assumptions of nb_of_author_det other than I0 hold in this model.
open RunEffects.Blocking in
example (D : Finset ℕ) :
    NomSepAlg.W1 ℕ (Heap ℕ) ∧ machine.Equivariant ∧
    (∀ π : FinPerm ℕ, ∀ φ p, p ∈ sem φ → π • p ∈ sem (π • φ)) ∧
    Supports (↑D : Set ℕ) thread ∧
    SSA.SC.Pool.DetR machine sem D thread emptyPart ∧
    ¬ SSA.SC.Pool.NbR machine sem (fun _ => ∅) D thread emptyPart :=
  ⟨Heap.w1, RunEffects.Blocking.equivariant, fun _ _ _ h => h.elim,
    (RunEffects.Blocking.valid D emptyPart).sup, det_not_nb D⟩

-- Although the type has two exits, the return bound picks the right one.
-- The lower program forks, joins and discards the fresh thread ID.
open Designated.SC.Std.UniformReserve.Fresh in
example :
    let all := fun B : SSA.Std.sigD16.Ty =>
      LTyR.arr (I := (thr ℕ).parts) (Γ := []) B ⟨fun _ => Set.univ, fun _ _ _ _ => trivial⟩ Fx.one
    SSA.SC.CEffLabR (.prod (all .unit) (all .unit)) left (all tid) := by
  intro all
  refine SSA.SC.CEffLabR.of_le (t := right) Heap.w1
    (fun γ x q hq D hd hk => (UniformSwap.square_on_runs γ x q hq D hd hk).2.2.1) ?_
  intro π γ x _ q hq D hd hk
  have sup := (UniformSwap.square_on_runs γ x q hq D hd hk).2.2.1.valid'.sup
  have ret : right.den γ x = Tree.ret (.inr ()) := by cases γ; rfl
  rw [ret] at sup ⊢
  exact SSA.SC.EffAtR.ret (Machine.supported_ret_subset sup) (Fx.has_one π)

end SSA
