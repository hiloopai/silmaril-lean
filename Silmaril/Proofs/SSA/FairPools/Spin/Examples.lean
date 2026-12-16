module

public import Silmaril.SSA.FairPools.Spin.Defs
import Silmaril.Proofs.SSA.FairPools.Spin.Labels
import Silmaril.Proofs.SSA.FairPools.Spin.Progress
import Silmaril.Proofs.SSA.FairPools.Spin.Finite

/-! Three counterexamples using actual CAS words. The first builds on
`RAModelBridge.Spin.poll_diverges` from the Stage 8 extension. -/

public section

namespace SSA.FairPools.Spin.Proofs
open Nom RAModelBridge RAModelBridge.Spin
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {root ℓ a : A} {j : Thr A}
  {c : State A PUnit} {r : ℕ} {t : Tree (thrSig A (RAModelBridge.Sig A)).R PUnit}

private def spin (root : A) (h : Miss c Thr.main ℓ r) : Trace root PUnit :=
  ⟨fun _ => c, fun _ => Thr.main, fun _ => ∅, fun _ => some (ℓ,r), fun _ => ⟨rfl,rfl,h⟩⟩

private theorem solo (hs : c.thr = FMap.empty) (ht : c.pool.tree j = some t) : j = Thr.main := by
  cases j with
  | inr u => cases u; rfl
  | inl b => simp [St.tree, State.pool, hs] at ht

private theorem fair_solo (hs : c.thr = FMap.empty) (h : Miss c Thr.main ℓ r) :
    (spin root h).fair .strong := by
  intro i hi k
  obtain ⟨_,_,he⟩ := hi k
  obtain ⟨_, ht⟩ := has_tree he
  exact ⟨k, le_rfl, (solo hs ht).symm⟩

theorem stale_polls (root ℓ : A) :
    let c := poll root ℓ
    Unblocked root c ∧ ¬ RAModelBridge.Diverges root c.decode ∧
      ∃ p : Trace root PUnit, (∀ k, p.state k = c) ∧ p.fair .strong ∧ ¬ p.propagates := by
  intro c
  have ht : c.pool.tree Thr.main = some (Tree.op (acq ℓ)) :=
    St.tree_init_main ⟨_, Tree.supports_op (supp_supports (acq ℓ))⟩
  have h : Phase c.pool ℓ root 1 := by
    refine ⟨?_, fun _ => ?_, by omega⟩
    · intro i t hn
      obtain rfl := solo (c := c) rfl hn
      exact .inr (.inl ⟨rfl, Option.some.inj (hn.symm.trans ht), le_rfl⟩)
    · simp [c, poll, snap, State.pool, Word.state, Word.post]
  obtain ⟨_,hr,_,hf⟩ := poll_diverges root ℓ
  obtain ⟨i,x,r,hm⟩ := retry.mp hr
  obtain rfl := solo (c := c) rfl hm.choose_spec.choose_spec.choose_spec.1
  have hs := fair_solo (root := root) (c := c) rfl hm
  exact ⟨moving h, hf, spin root hm, fun _ => rfl, hs, fun hp =>
    hf (reflected (.inr ⟨spin root hm, rfl, hs, hp⟩) (moving h))⟩

private theorem main_held (o : Option A) :
    (heldPool root ℓ o).pool.tree Thr.main = some (Tree.op (acq ℓ)) := by
  cases o <;> exact St.tree_init_main ⟨_, Tree.supports_op (supp_supports (acq ℓ))⟩

private theorem word_held (o : Option A) :
    (heldPool root ℓ o).words.val ℓ = some (Word.fresh.hit .zero .zero) :=
  FMap.val_single_self _ _

private theorem miss_held (o : Option A) : Miss (heldPool root ℓ o) Thr.main ℓ 1 :=
  ⟨Tree.ret, _, _, main_held o, word_held o, RA.Hist.add_msg_self _ _ _⟩

private theorem newest (o : Option A) : (spin root (miss_held (root := root) (ℓ := ℓ) o)).latest := by
  intro k x n w he hw
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  obtain rfl := Option.some.inj ((word_held o).symm.trans hw)
  rfl

theorem starved_release (root ℓ a : A) :
    let c := heldPool root ℓ (some a)
    Unblocked root c ∧ ¬ RAModelBridge.Diverges root c.decode ∧
      ∃ p : Trace root PUnit, (∀ k, p.state k = c) ∧ p.latest ∧ ¬ p.fair .weak := by
  intro c
  have hu : c.pool.tree (Sum.inl a) = some (Tree.op (rel ℓ)) :=
    St.tree_addThr_self (St.init (Tree.op (acq ℓ))) a ⟨_, Tree.supports_op (supp_supports (rel ℓ))⟩
  have h : Phase c.pool ℓ a 2 := by
    refine ⟨?_, by omega, fun _ => ⟨?_, hu⟩⟩
    · intro i t ht
      cases i with
      | inr u =>
        cases u
        exact .inr (.inl ⟨rfl, Option.some.inj (ht.symm.trans (main_held (some a))), by omega⟩)
      | inl b =>
        by_cases e : b = a
        · subst b
          exact .inr (.inr ⟨rfl, Option.some.inj (ht.symm.trans hu), le_rfl⟩)
        have hb := St.inl_mem_threads.mp (St.mem_threads.mpr ⟨_, ht⟩)
        change b ∈ insert a (∅ : Finset A) at hb
        exact (e (Finset.mem_singleton.mp hb)).elim
    · simp [c, heldPool, snap, State.pool, Word.state, Word.hit]
  let p := spin root (miss_held (root := root) (ℓ := ℓ) (some a))
  have hl : p.latest := newest _
  exact ⟨moving h, finite h, p, fun _ => rfl, hl, fun hf =>
    finite h (reflected (.inr ⟨p,rfl,hf,propagates hl⟩) (moving h))⟩

theorem blocked (root ℓ : A) :
    let c := heldPool root ℓ none
    BlockedSpin root c ∧ ¬ RAModelBridge.Diverges root c.decode ∧
      ∃ p : Trace root PUnit, (∀ k, p.state k = c) ∧ p.fair .strong ∧ p.latest := by
  intro c
  have hm := miss_held (root := root) (ℓ := ℓ) none
  have hn : ¬ ∃ B d, Advance root c B d := by
    rintro ⟨B,d,ha⟩
    obtain ⟨i,ht⟩ := advance.mp ha
    obtain ⟨_,hi⟩ := has_tree (.inl ⟨B,d,ht⟩)
    obtain rfl := solo (c := c) rfl hi
    cases takes_free (main_held none) (word_held none) ht
  refine ⟨⟨retry.mpr ⟨_,_,_,hm⟩, hn⟩, ?_, spin root hm, fun _ => rfl, fair_solo rfl hm, newest _⟩
  rintro ⟨I,hi,hI⟩
  rcases hI _ hi with ⟨i,ht⟩ | ⟨B,_,ha,_⟩
  · obtain rfl := solo (c := c) rfl ht
    exact Tree.bot_ne_node _ _ (Option.some.inj (ht.symm.trans (main_held none)))
  obtain ⟨d,h,_⟩ := advance_realize ha
  exact hn ⟨B,d,h⟩

end
end SSA.FairPools.Spin.Proofs
