module

public import Silmaril.SSA.UniformTotal.Example.Defs
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrderRules.Thms
public import Silmaril.SSA.UniformTotal.Restore.Thms
public import Silmaril.SSA.UniformTotal.Invariant.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms
import Silmaril.Proofs.SSA.UniformTotal.Example

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.TotalBounds.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

variable {l : SSA.Std.sigD16.LTy} {Post : PostL T l} {x : (model ℕ).lab l}
  {D : Finset ℕ} {ℓ : ℕ}

/-- The fitting start is independent of the token and reservation. -/
theorem fits (o : Obs) :
    HasStart (model ℕ).sig ((model ℕ).lab l) T.sem D (holding ℓ o).1 :=
  Proofs.fits o

theorem missing_level (o : Obs) :
    ¬ HeldInv T.lvl (holding ℓ o).1 ∅ :=
  Proofs.missing_level o

theorem wf : WellFounded decrease :=
  Proofs.wf

/-- The ceiling-1 bound works at every reservation covering the holding. -/
theorem relock (hx : Supports (↑D : Set ℕ) (Tree.ret x : T.Tr ((model ℕ).lab l)))
    (hp : supp (holding ℓ before).1 ⊆ D) (post : holding ℓ after ∈ Post x) :
    Bounds Post D (Tree.ret x) (releaseN ℓ (acquireN ℓ (Tree.ret x))) (holding ℓ before) :=
  Proofs.relock hx hp post

theorem handler_total (o : Obs) : Lab (result o) handler (result o) :=
  Proofs.handler_total o

theorem body_total (o : Obs) : Lab (roundPost o) body.wkG (entry o) :=
  Proofs.body_total o

/-- The subject performs exactly one round and passes its result to the handler. -/
theorem loop_den (γ : (model ℕ).env Γ) (e : (model ℕ).lab K) :
    loop.den γ e = Tree.ret e :=
  Proofs.loop_den γ e

/-- Both ghost slices admit their respective holding at the same hidden entry. -/
theorem admits (o : Obs) (γ : (model ℕ).env Γ) (e : (model ℕ).lab K) :
    holding γ.2 o ∈ (entry o).ex.at γ e ∧ holding γ.2 before ∈ (entry o).ex.at γ e :=
  Proofs.admits o γ e

/-- At one fixed reservation the intersection forces an exit lockset
satisfying both token tests. Even the ceilings can be identical. -/
theorem no_common {o : Obs} {m : WithTop ℕ} (allowed : o.Allows m ∅) (different : o ≠ before)
    (γ : (model ℕ).env Γ) (e : (model ℕ).lab K)
    (b : T.Tr ((model ℕ).lab K)) (D : Finset ℕ) :
    ¬ (LeRet (model ℕ).Mt T.sem D (loop.den γ e) b (holding γ.2 o).1 ∧
       SafeAtT (result o) γ D b (holding γ.2 o) m ∅ ∧
       SafeAtT (result o) γ D b (holding γ.2 before) 1 ∅) :=
  Proofs.no_common allowed different γ e b D

/-- The uniform total reading fails the semantic fixTotal step. -/
theorem not_loop {o : Obs} {m : WithTop ℕ} (allowed : o.Allows m ∅) (different : o ≠ before) :
    ¬ Lab (result o) loop (entry o).ex :=
  Proofs.not_loop allowed different

/-- The same conclusion has a pointwise witness. -/
theorem loop_pointwise (o : Obs) (γ : (model ℕ).env Γ) (e : (model ℕ).lab K) :
    Pointwise (T := T) ((result o).at γ) (supp γ ∪ supp e) (loop.den γ e) ((entry o).ex.at γ e) :=
  Proofs.loop_pointwise o γ e

/-- O2 uses only the high slice. The receiver is a return on every part. -/
theorem done_total : Reg out done pre :=
  Proofs.done_total

theorem done_ro (γ : (model ℕ).env Γ) (p : Part ℕ (Heap ℕ) T.Fml) (D : Finset ℕ) :
    RoR (model ℕ).Mt T.sem D (done.den γ) p :=
  Proofs.done_ro γ p D

theorem start_mem (γ : (model ℕ).env Γ) : holding γ.2 before ∈ start.sat γ :=
  Proofs.start_mem γ

/-- The total-mode invariant and the output disagree on the obligation token. -/
theorem goal_empty (γ : (model ℕ).env Γ) (e : (model ℕ).lab K) : goal.at γ e = ∅ :=
  Proofs.goal_empty γ e

/-- Even when the tree may depend on D, m and O there is no witness at this input. -/
theorem no_bound (γ : (model ℕ).env Γ) (D : Finset ℕ) (b : T.Tr ((model ℕ).lab K)) :
    ¬ (LeRet (model ℕ).Mt T.sem D (done.den γ) b (holding γ.2 before).1 ∧
       SafeAtT goal γ D b (holding γ.2 before) 1 ∅) :=
  Proofs.no_bound γ D b

theorem not_pointwise (γ : (model ℕ).env Γ) :
    ¬ Pointwise (T := T) (goal.at γ) (supp γ) (done.den γ) (start.sat γ) :=
  Proofs.not_pointwise γ

theorem not_done : ¬ Reg goal done start :=
  Proofs.not_done

/-- These are the full run effects of the subject terms, including
the predicate at every reached label. -/
theorem body_effect (o : Obs) : V4b3f8f5b.SC.CEffLabR (roundPost o) body.wkG (entry o) :=
  Proofs.body_effect o

theorem handler_effect (o : Obs) : V4b3f8f5b.SC.CEffLabR (result o) handler (result o) :=
  Proofs.handler_effect o

theorem done_effect : V4b3f8f5b.SC.CEffRegR out done pre Fx.one :=
  Proofs.done_effect

end
end SSA.Pool.TotalBounds.Example
