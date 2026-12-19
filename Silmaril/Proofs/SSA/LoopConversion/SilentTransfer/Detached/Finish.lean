module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Detached.Defs
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Detached.Stop
import Silmaril.SSA.LoopConversion.Store.Write

/-! Schedule the workers of a returned batch. The local-first
rule and the machine are Neel Krishnaswami's. See
[the notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md). -/

namespace SSA.LoopConversion.SilentTransfer.Proofs.Detached

open Pool Nom SepAlg Designated.SC.Std
open scoped ProdAlg
noncomputable section

variable {A Y : Type} [DecidableEq A] [Infinite A] [Nominal A Y]
  {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y} {D : Finset A} {q : E.Q}

private theorem worker {a : A} {p : Part A (Heap A) (thr A).Fml} {c : (thr A).Tr Y}
    (ok : BaseToStop c) (ht : σ.pool.val a = some (c, p))
    (kn : Known E D σ q) (gd : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
    (hi : (sys (model A).Mt (thr A).sem E).Inf (D, σ, q)) :
    ∃ U τ, τ.pool = σ.pool.erase a ∧ τ.out = σ.out ∧
      (sys (model A).Mt (thr A).sem E).SReach (D, σ, q) (U, τ, q) ∧
        (sys (model A).Mt (thr A).sem E).Inf (U, τ, q) := by
  induction ok generalizing D σ p with
  | stop =>
    obtain ⟨z, fit⟩ := gd.fits
    have al := FMap.mem_dom_of_eq_some ht
    have idKnown := Cfg.ids_of_supportsD16 kn.pool (Finset.mem_union_left _ al)
    obtain ⟨Q, tok, post⟩ := (gd.safe _ _ _ ht).unfold.stop _ Tree.stopT_eq
    have res := kn.whole_sub (thr A).sem_smul fit
    cases entry : σ.th.val a with
    | none =>
      obtain ⟨r, join⟩ := bigJoin_join (Cfg.thr_mem_slots.mpr al) Cfg.rest_mem_slots (by simp) fit.prod
      rw [Cfg.part_thr_of ht] at join
      obtain ⟨go, iff⟩ := stopRest_marks (M := (model A).Mt) (E := E) fit res idKnown ht tok entry post join
      refine ⟨D, _, ?_, ?_, .single go, iff.mp hi⟩ <;> rfl
    | some cell =>
      obtain ⟨R, e⟩ := cell
      have whole := Cfg.tok_whole fit.prod tok
      cases e with
      | stopped r => rw [fit.agree.stopped a R r entry] at whole; cases whole
      | running =>
        have eq : R = Q := congrArg Excl.val (Option.some.inj ((fit.agree.runs a R entry).symm.trans whole))
        subst R
        obtain ⟨go, iff⟩ := stop_marks (M := (model A).Mt) (E := E) fit res idKnown ht tok entry post
        refine ⟨D, _, ?_, ?_, .single go, iff.mp hi⟩ <;> rfl
  | @base i v κ _ ih =>
    have loc := Designated.Ref.Model.mt_localAct (I := model A) SSA.Std.localActD16 Heap.w1
    have pers := Designated.Ref.Model.mt_persAct (I := model A) SSA.Std.localActD16 Heap.w1
    obtain ⟨_, st, tail⟩ := advance_inf Heap.w1 mt_equivariant mt_noInvent pers (thr A).sem_smul
      (loc _) kn gd ht (fun _ _ _ => Store.bridge.i0 _ _) hi
    have next := kn.step Heap.w1 st.step
    have good := st.step.goodRev gd
    obtain ⟨_, _, _, b, _, w, _, _, _, _, _, _, rfl⟩ := st.inv ht
    obtain ⟨U, τ, pool, out, path, yes⟩ := ih b (σ := σ.setThr a (κ b) (w, p.2))
      (FMap.val_insert_self ..) next good tail
    exact ⟨U, τ, pool.trans (fmap_erase_insert_self ..), out, path.head st.step, yes⟩

public theorem finishWorkers
    (ok : ∀ a c p, σ.pool.val a = some (c, p) → BaseToStop c)
    (kn : Known E D σ q) (gd : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
    (hi : (sys (model A).Mt (thr A).sem E).Inf (D, σ, q)) :
    ∃ U τ, (sys (model A).Mt (thr A).sem E).SReach (D, σ, q) (U, τ, q) ∧
      τ.out = σ.out ∧ τ.pool.dom = ∅ ∧ (sys (model A).Mt (thr A).sem E).Inf (U, τ, q) := by
  generalize size : σ.pool.dom.card = n
  induction n using Nat.strongRecOn generalizing D σ with
  | ind n ih =>
    by_cases empty : σ.pool.dom = ∅
    · exact ⟨D, σ, .refl, rfl, empty, hi⟩
    obtain ⟨a, al⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp al
    obtain ⟨V, ρ, pool, same, path, yes⟩ := worker (ok a c p ht) ht kn gd hi
    have shorter : ρ.pool.dom.card < n := by rw [pool, ← size]; exact Finset.card_erase_lt_of_mem al
    have workers : ∀ a c p, ρ.pool.val a = some (c, p) → BaseToStop c := by
      intro i f b hit
      rw [pool] at hit
      have ne := (Finset.mem_erase.mp (FMap.mem_dom_of_eq_some hit)).1
      rw [FMap.val_erase_of_ne _ ne] at hit
      exact ok _ _ _ hit
    obtain ⟨U, τ, rest, out, done, marks⟩ := ih _ shorter workers (Known.reach Heap.w1 path.reach kn)
      (GoodRev.reach path.reach gd) yes rfl
    exact ⟨U, τ, path.trans rest, out.trans same, done, marks⟩

public theorem finish
    (ok : DetachedWorkers σ) (kn : Known E D σ q) (gd : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
    (hi : (sys (model A).Mt (thr A).sem E).Inf (D, σ, q)) :
    ∃ U τ, (sys (model A).Mt (thr A).sem E).SReach (D, σ, q) (U, τ, q) ∧
      τ.out = σ.out ∧ τ.pool.dom = ∅ ∧ (sys (model A).Mt (thr A).sem E).Inf (U, τ, q) :=
  finishWorkers (fun a c p ht => (ok a c p ht).2) kn gd hi

end
end SSA.LoopConversion.SilentTransfer.Proofs.Detached
