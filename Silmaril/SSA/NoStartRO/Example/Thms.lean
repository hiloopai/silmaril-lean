module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelowRo.Thms
public import Silmaril.SSA.NoStartRO.Example.Defs
public import Silmaril.SSA.NoStartRO.Exit.Thms
import Silmaril.Proofs.SSA.NoStartRO.Example

/-! Independent answer to **Neel Krishnaswami**'s question in *ssa-v2*,
`notes/concurrent/total-runs.md` §10.5, decision 78 at
`cca8a962e129308e1466db1fc2d63aa56455f8c2`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.NoStartRO.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom Pool SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] (a : A)
  {q : LPart A (Heap A) (thr A).Fml}

theorem mem_left : q ∈ pre.sat (left a) ↔ q = before a := Proofs.mem_left a

theorem mem_right : q ∈ pre.sat (right a) ↔ q = after a := Proofs.mem_right a

theorem mem_out (γ : (model A).env Γ) (x : (model A).lab K) :
    q ∈ out.at γ x ↔ q = after γ.1.2 := Proofs.mem_out γ x

/-- Strengthening changes no admitted input. -/
theorem mem_inputs {γ : (model A).env Γ} : q ∈ inputs.sat γ ↔ q ∈ pre.sat γ := by
  constructor
  · rintro ⟨p, _, ⟨h, _⟩, rfl, j⟩; exact (join_func j (join_emp p)).symm ▸ h
  · exact fun h => ⟨q, emp, ⟨h, h⟩, rfl, join_emp _⟩

/-- The outer invariant is precise and has exactly the resource at the original exit. -/
theorem protected_part : Precise (thr A).sem (inner a) ∧ (thr A).sem (inner a) = {(after a).1} :=
  ⟨thr_precise _, rfl⟩

/-- There are no held locks on either side. Every lockset is compatible. -/
theorem compatible (O : Finset ℕ) :
    HeldInv (thr A).lvl (before a).1 O ∧ HeldInv (thr A).lvl (after a).1 O :=
  ⟨(noHeld_cell_iff.mpr rfl).heldInv, (noHeld_cell_iff.mpr rfl).heldInv⟩

theorem pre_free : (pre (A := A)).LocksetFree := CAssn.LocksetFree.assn entry

theorem out_free (γ : (model A).env Γ) (x : (model A).lab K) : NoLockset (out.at γ x) :=
  CAssn.LocksetFree.assn result γ

theorem no_start (D : Finset A) :
    ¬ HasStart (model A).sig Unit (thr A).sem D (before a).1 := Proofs.no_start a D

theorem fits (D : Finset A) :
    HasStart (model A).sig Unit (thr A).sem D (after a).1 := Proofs.fits a D

theorem den_left : program.den (left a) = destroyN a (Tree.ret ()) := Proofs.den_left a

theorem den_right : program.den (right a) = Tree.ret () := Proofs.den_right a

/-- The source program itself meets the original threadwise contract. -/
theorem thread_total : (scTot (thr A)).ValidReg out program pre := Proofs.thread_total

theorem pointwise : (SSA.Ref.scTotBelow (thr A)).ValidReg out program pre :=
  fun γ => SSA.Ref.scTot_validAt_below (thread_total γ)

theorem hereditary : (SSA.Ref.scTotCl (thr A)).ValidReg out program pre :=
  fun γ => SSA.Ref.scTot_validAt_cl (thread_total γ)

/-- All run predicates of the unit effect and their exit tests hold. -/
theorem effect : V4b3f8f5b.SC.CEffRegR (out (A := A)) program pre Fx.one :=
  Proofs.effect

/-- The strengthened partial judgement is valid on both branches. -/
theorem partial_valid : (scRuns (thr A)).ValidReg strengthened program inputs :=
  Proofs.partial_valid

theorem right_total :
    (scTot (thr A)).ValidAt (strengthened.at (right a)) (supp (right a))
      (program.den (right a)) (inputs.sat (right a)) :=
  Proofs.right_total a

/-- At the left input the strengthened exit is impossible for every result. -/
theorem post_empty (x : (model A).lab K) : strengthened.at (left a) x = ∅ :=
  Proofs.post_empty a x

/-- Neither enlarging the reservation nor changing the tree can produce
a hereditary witness at the admitted ceiling zero. -/
theorem no_tree (D : Finset A) (O : Finset ℕ) (c : (thr A).Tr ((model A).lab K)) :
    ¬ SSA.SC.Pool.TotCl (model A).Mt (thr A).sem (thr A).lvl
      (fun O' _ => postPT (strengthened.at (left a)) Obs.none O O') (fun _ _ => ∅)
      D c (before a).1 0 O :=
  Proofs.no_tree a D O c

/-- The strengthened total contract has no implementation in this context. -/
theorem invalid {ξ : Comp Γ} (r : CTm (thr A) Γ ξ K .reg) :
    ¬ (SSA.Ref.scTotCl (thr A)).ValidReg strengthened r inputs :=
  Proofs.invalid r

/-- Total read-only framing fails for both semantic closures on the
standard heap, even with lockset-free exits and invariant. -/
theorem counterexample :
    (pre (A := A)).LocksetFree ∧
    (∀ γ : (model A).env Γ, ∀ x, NoLockset (out.at γ x)) ∧
    V4b3f8f5b.SC.CEffRegR (out (A := A)) program pre Fx.one ∧ Fx.one.ro ∧
    (SSA.Ref.scTotBelow (thr A)).ValidReg out program pre ∧
    (SSA.Ref.scTotCl (thr A)).ValidReg out program pre ∧
    ¬ (SSA.Ref.scTotBelow (thr A)).ValidReg strengthened program inputs ∧
    ¬ (SSA.Ref.scTotCl (thr A)).ValidReg strengthened program inputs :=
  ⟨pre_free, out_free, effect, trivial, pointwise, hereditary,
    fun h => invalid program (fun γ => SSA.Ref.scTotBelow_validAt_cl (h γ)), invalid program⟩

end SSA.NoStartRO.Example
