module

public import Silmaril.Proofs.SSA.RAModelBridge.Spin.Consequences

public section

/-! Krishnaswami's lock program and a stale failed CAS in a one-thread pool. -/
namespace SSA.RAModelBridge.Spin.Proofs
open Nom SepAlg Ref
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

theorem lock_program (root : A) (g : Heap A) :
    let c := encode (start root (Std.prog2.den PUnit.unit) g)
    ¬ Faults root c ∧ ∀ B d, Run root c B d → ∃ B' x e, Exits root d B' x e := by
  have ht := lock_total root g
  rw [← decode_encode (start root (Std.prog2.den PUnit.unit) g)] at ht
  exact ⟨(correct ht.toCorrect).1, fun _ _ h => completion ht h⟩

theorem freed_cell_fault (root x : A) (v : Val A) :
    Faults root (encode (start root ((useAfterFree (A := A)).den (PUnit.unit, x)) (Heap.single x v))) := by
  rw [faults_iff, decode_encode]
  obtain ⟨d, h, hf, _⟩ := use_after_free_fault root x v
  exact ⟨_, d, .step h (.refl _), hf⟩

variable {root ℓ : A} {s s' : Scheduler A PUnit} {m m' : Memory A} {B : Finset A}

private theorem solo {i : Thr A} {t : Tree (thrSig A (Sig A)).R PUnit}
    (he : s.thr = FMap.empty) (h : s.tree i = some t) : i = Thr.main := by
  cases i with
  | inr u => cases u; rfl
  | inl a => simp [St.tree, he] at h

private theorem done_no_move (hd : s.Done PUnit.unit) (h : Move root s m B s' m') : False := by
  have hx := (St.done_iff.mp hd).2
  cases h with
  | base ht _ _ | fork ht _ _ | join ht _ | detach ht _ | newlock ht _ _
  | acquire ht _ | release ht _ | destroy ht _ =>
    exact not_ended_node (by intro e; cases e) (hx _ _ ht)

private abbrev acq (ℓ : A) : (thrSig A (Sig A)).Act := ⟨.inr .acquire, ℓ⟩

private theorem acquire_done (he : s.thr = FMap.empty)
    (ht : s.tree Thr.main = some (Tree.op (acq ℓ))) (hs : Move root s m B s' m') :
    s'.Done PUnit.unit := by
  cases hs with
  | base hn _ _ | fork hn _ _ | join hn _ | detach hn _ | newlock hn _ _ | release hn _ | destroy hn _ =>
    rw [solo he hn, ht] at hn
    cases (ActSig.Act.mk.inj (Tree.node_act_inj (Option.some.inj hn))).1
  | acquire hn _ =>
    obtain rfl := solo he hn
    have e := Option.some.inj (ht.symm.trans hn)
    obtain rfl := eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj e)).2
    obtain rfl := Tree.node_inj e
    refine ⟨Tree.fs_val (s := ∅) (Tree.supports_ret_iff.mpr fun _ _ => rfl), ?_⟩
    intro a v hv
    change s.thr.val a = some v at hv
    simp [he] at hv

private theorem acquire_finite {c : Config A PUnit} (he : c.pool.thr = FMap.empty)
    (ht : c.pool.tree Thr.main = some (Tree.op (acq ℓ))) : ¬ RAModelBridge.Diverges root c := by
  rintro ⟨I, hi, hn⟩
  rcases hn c hi with ⟨_, h⟩ | ⟨_, d, h, hi'⟩
  · rw [solo he h, ht] at h
    exact Tree.bot_ne_node _ _ (Option.some.inj h).symm
  have hd := acquire_done he ht h.1
  rcases hn d hi' with ⟨i, he⟩ | ⟨_, _, hs, _⟩
  · exact not_ended_bot ((St.done_iff.mp hd).2 i _ he)
  · exact done_no_move hd hs.1

theorem poll_diverges (root ℓ : A) :
    let c := poll root ℓ
    (∃ d, Advance root c ∅ d ∧ d.pool.Done PUnit.unit) ∧ Retry root c ∧
      Diverges root c ∧ ¬ RAModelBridge.Diverges root c.decode := by
  let c := poll root ℓ
  let w : Word A := (Word.fresh.hit .zero .zero).post .zero 0
  have ht : c.pool.tree Thr.main = some (Tree.op (acq ℓ)) :=
    St.tree_init_main ⟨_, Tree.supports_op (supp_supports (acq ℓ))⟩
  have he : c.pool.thr = FMap.empty := rfl
  have hw : c.words.val ℓ = some w := FMap.val_single_self _ _
  have hf : w.state = .free := rfl
  have hr : Retry root c := by
    refine ⟨Thr.main, ℓ, Tree.ret, w, _, ht, hw, probe_false_iff.mpr ⟨rfl, 1, lift .zero 1, ?_, rfl⟩⟩
    simp [w, Word.hist, Word.post, Word.hit, Word.fresh, Past.tick, Past.log, RA.Hist.add_msg_ne]
  have ha : ∃ d, Advance root c ∅ d :=
    ⟨_, _, _, _, .acquire ht hw (probe_true_iff.mpr ⟨hf, rfl, rfl⟩), Finset.disjoint_empty_left _, rfl⟩
  obtain ⟨d, h⟩ := ha
  exact ⟨⟨d, h, acquire_done he ht (advance_project h).1⟩, hr,
    spin_diverges (.refl _) hr, acquire_finite he ht⟩

end
end SSA.RAModelBridge.Spin.Proofs
