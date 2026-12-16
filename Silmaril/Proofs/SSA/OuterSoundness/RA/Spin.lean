module

public import Silmaril.SSA.OuterSoundness.RA.Locks

/-! # An unfair CAS execution of a derivable equation in Neel Krishnaswami's SSA -/

public section

namespace SSA.OuterSoundness.RA.Proofs

open Nom SepAlg Ref SSA.Std RAModelBridge
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sig} {l : sig.LTy}

private abbrev erase (t : CTm (thr A) Γ l .reg) (γ : (model A).env Γ) :=
  Tree.forget (t.den γ)

private theorem supported (t : CTm (thr A) Γ l .reg) (γ : (model A).env Γ) :
    HasSupp (𝔸 := A) (erase t γ) := ⟨_, Tree.forget_supports (t.supports_den γ)⟩

variable {root : A} {s : Spin.State A ((model A).lab l)}
  {r : CTm (thr A) [.base .lck] l .reg}

private theorem create
    (ht : s.pool.tree Thr.main = some (erase (.newlock (BodyIn.emp.fml 0) r) PUnit.unit)) :
    ∃ ℓ d, Spin.Advance root s {ℓ} d ∧
      d.pool.tree Thr.main = some (erase r (PUnit.unit, ℓ)) ∧ d.words.val ℓ = some .fresh := by
  obtain ⟨ℓ, hf⟩ := Infinite.exists_notMem_finset (s.known ∪ supp s.pool ∪ supp s.mem.heap)
  simp only [Finset.mem_union, not_or] at hf
  unfold erase at ht
  erw [CTm.den_newlock, Tree.forget_node] at ht
  have turn := Spin.Turn.newlock (root := root) (ws := s.words) (m := s.mem) ht hf.1.2 hf.2
  refine ⟨ℓ, _, ⟨_, _, _, turn, Finset.disjoint_singleton_left.mpr hf.1.1, rfl⟩, ?_, FMap.val_insert_self _ _ _⟩
  exact St.tree_setTree_self (s.pool.main_mem_threads) (supported r (PUnit.unit, ℓ))

variable {ℓ : A}

private theorem takeFree
    (ht : s.pool.tree Thr.main = some (erase (.acquire (.var .z) r) (PUnit.unit, ℓ)))
    (hw : s.words.val ℓ = some .fresh) :
    ∃ d P U, Spin.Advance root s ∅ d ∧
      d.pool.tree Thr.main = some (erase r (PUnit.unit, ℓ)) ∧ d.words.val ℓ = some (Spin.Word.fresh.hit P U) := by
  unfold erase at ht
  erw [CTm.den_acquire, Tree.forget_node] at ht
  erw [val_var_z (I := model A) (Γ := []) (A := .base .lck) PUnit.unit ℓ] at ht
  have turn := Spin.Turn.acquire (root := root) (m := s.mem) ht hw
    (Spin.probe_true_iff.mpr ⟨rfl, rfl, rfl⟩)
  refine ⟨_, _, _, ⟨_, _, _, turn, Finset.disjoint_empty_left _, rfl⟩, ?_, FMap.val_insert_self _ _ _⟩
  exact St.tree_setTree_self s.pool.main_mem_threads (supported r (PUnit.unit, ℓ))

private theorem releaseFirst {P U : SSA.RA.View A}
    (ht : s.pool.tree Thr.main = some (erase (.release (.var .z) r) (PUnit.unit, ℓ)))
    (hw : s.words.val ℓ = some (Spin.Word.fresh.hit P U)) :
    ∃ d V, Spin.Advance root s ∅ d ∧ d.pool.tree Thr.main = some (erase r (PUnit.unit, ℓ)) ∧
      d.words.val ℓ = some ((Spin.Word.fresh.hit P U).post V 0) := by
  unfold erase at ht
  erw [CTm.den_release, Tree.forget_node] at ht
  erw [val_var_z (I := model A) (Γ := []) (A := .base .lck) PUnit.unit ℓ] at ht
  have turn := Spin.Turn.release (root := root) (m := s.mem) (k := 0) ht hw
    (Spin.put_iff.mpr ⟨rfl, 0, rfl, rfl⟩)
  refine ⟨_, _, ⟨_, _, _, turn, Finset.disjoint_empty_left _, rfl⟩, ?_, FMap.val_insert_self _ _ _⟩
  exact St.tree_setTree_self s.pool.main_mem_threads (supported r (PUnit.unit, ℓ))

private theorem retrySecond {P U V : SSA.RA.View A}
    (ht : s.pool.tree Thr.main = some (erase (.acquire (.var .z) r) (PUnit.unit, ℓ)))
    (hw : s.words.val ℓ = some ((Spin.Word.fresh.hit P U).post V 0)) : Spin.Retry root s := by
  unfold erase at ht
  erw [CTm.den_acquire, Tree.forget_node] at ht
  erw [val_var_z (I := model A) (Γ := []) (A := .base .lck) PUnit.unit ℓ] at ht
  refine ⟨Thr.main, ℓ, _, _, _, ht, hw,
    Spin.probe_false_iff.mpr ⟨rfl, 1, Spin.lift U 1, ?_, rfl⟩⟩
  simp [Spin.Word.hist, Spin.Word.post, Spin.Word.hit, Spin.Word.fresh, Spin.Past.tick,
    Spin.Past.log, SSA.RA.Hist.add_msg_ne]

theorem privateLock_retry (root : A) (m : Memory A) (t : CTm (thr A) [] l .reg) :
    CanRetry root (Spin.encode (startAt root ((privateLock t).den PUnit.unit) m)) := by
  let s := Spin.encode (startAt root ((privateLock t).den PUnit.unit) m)
  have h : s.pool.tree Thr.main = some (erase (privateLock t) PUnit.unit) :=
    St.tree_init_main (supported _ _)
  obtain ⟨ℓ, d, hd, td, wd⟩ := create (root := root) h
  obtain ⟨e, P, U, he, te, we⟩ := takeFree (root := root) td wd
  obtain ⟨f, V, hf, tf, wf⟩ := releaseFirst (root := root) te we
  exact ⟨_, f, .step (.inl hd) (.step (.inl he) (.step (.inl hf) (.refl _))), retrySecond tf wf⟩

private theorem done_finite {X : Type} [Nominal A X] {c : Spin.State A X} {x : X}
    (hd : c.pool.Done x) : ¬ Spin.Diverges root c := by
  rintro ⟨I, hi, h⟩
  have hx := (St.done_iff.mp hd).2
  rcases h c hi with ⟨i, hb⟩ | ⟨B, d, hs, _⟩
  · exact not_ended_bot (hx _ _ hb)
  rcases hs with ha | ⟨_, _, i, ℓ, κ, w, V, ht, _⟩
  · obtain ⟨s, m, ws, turn, _⟩ := ha
    cases turn with
    | base ht _ _ | fork ht _ _ | join ht _ | detach ht _ | newlock ht _ _
    | acquire ht _ _ | release ht _ _ | destroy ht _ _ =>
      exact not_ended_node (by intro e; cases e) (hx _ _ ht)
  · exact not_ended_acquire ℓ κ (hx _ _ ht)

theorem exit7_done (root : A) (m : Memory A) :
    (startAt root ((exit7 (Γ := [])).den PUnit.unit) m).pool.Done (Val.num 7) := by
  have he : (exit7 (𝔸 := A) (Γ := [])).den PUnit.unit = Tree.ret (Val.num 7) := by
    change Tree.ret ((model A).val (numT (Γ := []) 7) PUnit.unit) = _
    rw [val_numT]
  unfold startAt
  rw [he, Tree.forget_ret]
  exact ⟨Tree.fs_val (Tree.supports_ret_iff.mpr (supp_supports _)), by simp [St.init]⟩

theorem spin_separates (root : A) (m : Memory A) :
    Spin.Diverges root (Spin.encode (startAt root ((privateLock (exit7 (Γ := []))).den PUnit.unit) m)) ∧
    ¬ Spin.Diverges root (Spin.encode (startAt root ((exit7 (Γ := [])).den PUnit.unit) m)) := by
  refine ⟨Spin.diverges_iff.mpr (.inr (privateLock_retry root m exit7)), ?_⟩
  apply done_finite (x := Val.num 7)
  have h := exit7_done root m
  rw [← Spin.decode_encode (startAt root ((exit7 (Γ := [])).den PUnit.unit) m)] at h
  exact h

end
end SSA.OuterSoundness.RA.Proofs
