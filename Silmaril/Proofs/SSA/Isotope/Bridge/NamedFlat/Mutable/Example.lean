module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Thms
import Silmaril.Semantics.ITree.Thms

/-! # Proofs: a write before a backedge, read by the next request -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.MutableExample

open Silmaril.SSA.LambdaRTL

theorem versioned_isSome : (compile loopR exits names).isSome := by decide
theorem typed_isSome :
    (compileTyped loopR exits names inputTypes (fun _ => rowType) (fun _ => num)).isSome := by decide
theorem stale_isSome : (elaborateCaptures loopR exits names).isSome := by decide
theorem not_readOnly : ¬ CFG.Cyclic.Captures.ReadOnly (Finset.univ.image names) loopR := by
  unfold CFG.Cyclic.Captures.ReadOnly
  decide

open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)

abbrev M := treeModel instr

/-- The store after one visit that read reply `m`: `p`, `y`, `r := m`, `t`. -/
def after (σ : Reg → Value Atom) (v : Value Atom) (m : Nat) : Reg → Value Atom :=
  upd (upd (upd (upd σ (N 1) v) (N 2) (atom m)) (N 0) (atom m)) (N 3)
    (if m = 0 then .inl .unit else .inr .unit)

/-- The transfer emitted by one visit of `A` after reply `m`. -/
def next (σ : Reg → Value Atom) (v : Value Atom) (m : Nat) : CFG.Cyclic.Transfer Reg Reg (Value Atom) :=
  if m = 0 then (N 9, atom m, upd (after σ v m) (N 4) .unit) else (N 10, .unit, upd (after σ v m) (N 5) .unit)

/-- **One mutable visit of `A`**: the request reads the current `r`. -/
theorem step_A (σ : Reg → Value Atom) (s : Nat) (hs : σ (N 0) = atom s) (v : Value Atom) :
    CFG.Cyclic.step M loopR.blocks (N 10, v, σ) = vis (.query s) fun m => pure (.inr (next σ v m)) := by
  simp [CFG.Cyclic.step, loopR, loopBlock, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval,
    M, treeModel, instr, upd, hs, atom, vis_bind]
  funext m
  by_cases hm : m = 0
  · subst hm
    simp [next, after, atom]
  · simp [next, after, atom, hm]

/-- **One stale (lexical) visit of `A`**: every visit restarts from the
initial store, so the request reads the initial `r`. -/
theorem stepSSA_A (σ : Reg → Value Atom) (s : Nat) (hs : σ (N 0) = atom s) (v : Value Atom) :
    CFG.Cyclic.stepSSA M loopR.blocks σ (N 10, v) =
      vis (.query s) fun m => pure (.inr (if m = 0 then (N 9, atom m) else (N 10, .unit))) := by
  simp only [CFG.Cyclic.stepSSA, loopR, List.lookup, beq_self_eq_true]
  rw [map_eq_pure_bind]
  simp [loopBlock, CFG.Body.evalJump, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval,
    M, treeModel, instr, upd, hs, atom, vis_bind]
  rw [map_eq_pure_bind, vis_bind]
  congr 1
  funext m
  by_cases hm : m = 0
  · subst hm
    simp
  · simp [hm]

theorem step_exit (σ : Reg → Value Atom) (x : Value Atom) :
    CFG.Cyclic.step M loopR.blocks (N 9, x, σ) = pure (.inl (N 9, x, σ)) := by
  rfl

theorem stepSSA_exit (σ : Reg → Value Atom) (x : Value Atom) :
    CFG.Cyclic.stepSSA M loopR.blocks σ (N 9, x) = pure (.inl (N 9, x)) := by
  rfl

/-- The actual mutable run from a pending transfer, with numbered exits. -/
noncomputable def resumeMut (t : CFG.Cyclic.Transfer Reg Reg (Value Atom)) :=
  iter (CFG.Cyclic.step M loopR.blocks) t >>= fun t => pure (treeExitNumber exits (obs t))

/-- The stale lexical run from a transfer, with numbered exits. -/
noncomputable def resumeStale (σ : Reg → Value Atom) (p : Reg × Value Atom) :=
  iter (CFG.Cyclic.stepSSA M loopR.blocks σ) p >>= fun p => pure (treeExitNumber exits p)

theorem resumeMut_A (σ : Reg → Value Atom) (s : Nat) (hs : σ (N 0) = atom s) (v : Value Atom) :
    resumeMut (N 10, v, σ) = vis (.query s) fun m =>
      if m = 0 then pure (treeExitNumber exits (N 9, atom 0))
      else resumeMut (N 10, .unit, upd (after σ v m) (N 5) .unit) := by
  unfold resumeMut
  rw [congrFun (iterate_fixpoint _) (N 10, v, σ), step_A σ s hs v]
  simp only [vis_bind, pure_bind, Sum.elim_inr]
  congr 1
  funext m
  by_cases hm : m = 0
  · subst hm
    simp only [next, ↓reduceIte]
    rw [congrFun (iterate_fixpoint _) _, step_exit]
    simp only [pure_bind, Sum.elim_inl]
    rfl
  · simp only [next, hm, ↓reduceIte]

theorem resumeStale_A (σ : Reg → Value Atom) (s : Nat) (hs : σ (N 0) = atom s) (v : Value Atom) :
    resumeStale σ (N 10, v) = vis (.query s) fun m =>
      if m = 0 then pure (treeExitNumber exits (N 9, atom 0)) else resumeStale σ (N 10, .unit) := by
  unfold resumeStale
  rw [congrFun (iterate_fixpoint _) (N 10, v), stepSSA_A σ s hs v]
  simp only [vis_bind, pure_bind, Sum.elim_inr]
  congr 1
  funext m
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte]
    rw [congrFun (iterate_fixpoint _) _, stepSSA_exit]
    simp only [pure_bind, Sum.elim_inl]
  · simp only [hm, ↓reduceIte]

/-- The actual mutable run, observed with numbered exits. -/
noncomputable def mutTree (σ : Reg → Value Atom) :=
  CFG.Cyclic.run M loopR σ >>= fun t => pure (treeExitNumber exits (obs t))

/-- The stale lexical run, with numbered exits. -/
noncomputable def staleTree (σ : Reg → Value Atom) :=
  CFG.Cyclic.runSSA M loopR σ >>= fun p => pure (treeExitNumber exits p)

theorem mutTree_eq (σ : Reg → Value Atom) : mutTree σ = resumeMut (N 10, .unit, σ) := rfl

theorem staleTree_eq (σ : Reg → Value Atom) : staleTree σ = resumeStale σ (N 10, .unit) := by
  unfold staleTree resumeStale
  have he : loopR.entry.evalJump M σ = pure (N 10, .unit) := rfl
  simp only [CFG.Cyclic.runSSA, he, pure_bind]

theorem after_r (σ : Reg → Value Atom) (v : Value Atom) (m : Nat) :
    upd (after σ v m) (N 5) .unit (N 0) = atom m := by
  simp [after, upd]

/-- **The written value is the next request operand.** From `r = 7`, after
the reply `3`, the mutable run asks `query 3`, while the stale run asks
`query 7` again. -/
theorem mut_ne_stale (σ : Reg → Value Atom) (hs : σ (N 0) = atom 7) : mutTree σ ≠ staleTree σ := by
  rw [mutTree_eq, staleTree_eq]
  intro h
  rw [resumeMut_A σ 7 hs, resumeStale_A σ 7 hs] at h
  have h2 := congrArg (fun t => t.observe 2) h
  simp only [vis, Part.some_inj, Silmaril.Elgot.ITree.Visible.vis.injEq, heq_eq_eq, true_and] at h2
  have h3 := congrFun h2 3
  simp only [show (3 : Nat) ≠ 0 by decide, ↓reduceIte] at h3
  rw [resumeMut_A _ 3 (after_r σ .unit 3), resumeStale_A σ 7 hs] at h3
  simp only [vis, Part.some_inj, Silmaril.Elgot.ITree.Visible.vis.injEq, heq_eq_eq] at h3
  exact absurd (Event.query.inj h3.2.1) (by decide)

open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (region)

/-- The versioned elaboration, threading `r` through the packets. -/
noncomputable def versioned := (compile loopR exits names).get versioned_isSome

/-- The stale elaboration, which treats `r` as a read-only capture. -/
noncomputable def stale := (elaborateCaptures loopR exits names).get stale_isSome

/-- **The live register is a typed block-parameter field**: the versioned
elaboration is typed with input `r : num` and row type `unit × (num × unit)`. -/
theorem versioned_hasType : versioned.HasType inputTypes (fun _ => rowType) (fun _ => num) := by
  have h := ((compileTyped loopR exits names inputTypes (fun _ => rowType) (fun _ => num)).get typed_isSome).property
  have e : ((compileTyped loopR exits names inputTypes (fun _ => rowType) (fun _ => num)).get typed_isSome).val =
      versioned := Option.some.inj (h.1.symm.trans (Option.some_get versioned_isSome).symm)
  rw [← e]
  exact h.2

/-- **The actual mutable run is the versioned elaboration's run**, from any
store and any environment holding the store's `r`. -/
theorem mutTree_versioned (σ : Reg → Value Atom) (env : Env Atom) (h : env 0 = σ (N 0)) :
    mutTree σ = region instr env versioned.erase :=
  mutable_run_tree_proof instr loopR exits names (Option.some_get _).symm σ env fun i => by
    fin_cases i
    exact h

/-- The stale elaboration's run is the lexical run, which restarts every
visit from the initial store. -/
theorem staleTree_region (σ : Reg → Value Atom) (env : Env Atom) (h : env 0 = σ (N 0)) :
    staleTree σ = region instr env stale.erase :=
  runSSA_tree_captures' instr loopR exits names (Option.some_get _).symm σ env fun i => by
    fin_cases i
    exact h

/-- **Separation**: the versioned and stale compilations have different
runs. -/
theorem versioned_ne_stale :
    region instr (fun _ => atom 7) versioned.erase ≠ region instr (fun _ => atom 7) stale.erase := by
  rw [← mutTree_versioned (fun _ => atom 7) _ rfl, ← staleTree_region (fun _ => atom 7) _ rfl]
  exact mut_ne_stale _ rfl

/-- **The checked bridge and separation**, packaged over the accepted
targets. -/
theorem bridge_and_separation :
    ∃ target stale',
      compile loopR exits names = some target ∧
      elaborateCaptures loopR exits names = some stale' ∧
      target.HasType inputTypes (fun _ => rowType) (fun _ => num) ∧
      (∀ (σ : Reg → Value Atom) (env : Env Atom), env 0 = σ (N 0) →
        mutTree σ = region instr env target.erase ∧ staleTree σ = region instr env stale'.erase) ∧
      region instr (fun _ => atom 7) target.erase ≠ region instr (fun _ => atom 7) stale'.erase :=
  ⟨versioned, stale, (Option.some_get _).symm, (Option.some_get _).symm, versioned_hasType,
    fun σ env h => ⟨mutTree_versioned σ env h, staleTree_region σ env h⟩, versioned_ne_stale⟩

end Silmaril.Isotope.Bridge.NamedFlat.MutableExample
