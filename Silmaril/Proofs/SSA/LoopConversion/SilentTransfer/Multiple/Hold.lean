module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Multiple.Choose

/-! Hold a returned batch at its continuation before putting it in the
outbox. The peer and its mark flag are unchanged in Krishnaswami's gate. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs.Multiple

open Nom SepAlg Machine Pool Designated.SC.Std Sys.MarkRank
open scoped ProdAlg
noncomputable section

variable {A X Y Z : Type} [DecidableEq A] [Infinite A]
  [Nominal A X] [Nominal A Y]

abbrev Peer (E : Watch A Y) := Scene A Y × State A × E.Q
abbrev gate (E : Watch A Y) (c : X → (thr A).Tr (Y ⊕ X)) := E.loop (model A).Mt (thr A).sem c fun _ => False
abbrev GState (E : Watch A Y) (X : Type) := Finset A × Scene A (Y ⊕ X) × (Peer E × Bool)

variable {E : Watch A Y} [MulAction (FinPerm A) E.Q]
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)}
  {b : Y ⊕ X → (thr A).Tr (Y ⊕ Z)} {t : A} {u v : GState E X}

def Held (b : Y ⊕ X → (thr A).Tr (Y ⊕ Z)) (σ : Scene A (Y ⊕ X)) (ρ : Scene A (Y ⊕ Z)) : Prop :=
  ∃ τ, Unret σ.out.dom σ τ ∧ PRel (Cont b) NoRes τ ρ

omit [Nominal A X] [Nominal A Y] in
private theorem labels {l : MvLbl A (Heap A) (thr A).Fml (Y ⊕ X)}
    {l' : MvLbl A (Heap A) (thr A).Fml (Y ⊕ Z)} {l₀ : MvLbl A (Heap A) (thr A).Fml Y}
    (r : LRel NoRes l l') (s : LRel NoRes l l₀) : LRel NoRes l' l₀ := by
  cases r <;> cases s
  · exact .quiet
  · exact .node _
  contradiction

private theorem held_step {ρ : Scene A (Y ⊕ Z)}
    (kn : Known (gate E c) u.1 u.2.1 u.2.2) (rel : Held b u.2.1 ρ) (step : (system (gate E c)).step u v) :
    ∃ ρ', Held b v.2.1 ρ' ∧ (system (gate E d)).Reach (u.1, ρ, u.2.2) (v.1, ρ', v.2.2) := by
  obtain ⟨τ, un, pr⟩ := rel
  cases step with
  | @mk D σ σ' q i B N z fit st fresh =>
    have ni : i ∉ σ.out.dom := Finset.disjoint_left.mp fit.out st.mem_pool
    by_cases ret : ∃ x p, σ.pool.val i = some (Tree.ret x, p)
    · obtain ⟨x, p, ht⟩ := ret
      obtain ⟨rfl, rfl, rfl⟩ := st.ret_inv ht
      refine ⟨ρ, ⟨τ, ?_, pr⟩, ?_⟩
      · change Unret (σ.out.insert i (x, p)).dom _ _
        rw [FMap.dom_insert]
        exact un.ret ht ni (FMap.not_mem_dom_iff.mp ni)
      have hz := kn.whole_sub (thr A).sem_smul fit
      dsimp only at hz ⊢
      rw [Finset.union_empty, Finset.union_eq_left.mpr hz]
      exact .refl _
    push Not at ret
    obtain ⟨τ', st', un'⟩ := st.unret un fit ret
    obtain ⟨ρ', edge, pr'⟩ := st'.rel pr (fun a a' p h h' non => by
      obtain ⟨_, eq, ea⟩ := pr.thr h
      obtain rfl := (Prod.mk.inj (Option.some.inj (h'.symm.trans eq))).1
      rw [show _ = Tree.bind a b from ea]
      exact head_cont b non (fun x e => ret x p (by rw [← (un.same i ni).1, ← e]; exact h)))
    exact ⟨ρ', ⟨τ', un', pr'⟩, .step (.mk (pr.fitsAt (un.fitsAt fit)) edge fresh)⟩

omit [Nominal A X] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
private theorem held_move {ρ : Scene A (Y ⊕ Z)} {bit : Bool}
    (id : t ∈ u.1) (only : ∀ s ∈ u.2.1.out.dom, s = t)
    (rel : Held b u.2.1 ρ) (mv : (system (gate E c)).move u bit v) :
    Gone t v ∨ ∃ ρ', Held b v.2.1 ρ' ∧ (system (gate E d)).move (u.1, ρ, u.2.2) bit (v.1, ρ', v.2.2) := by
  obtain ⟨τ, un, pr⟩ := rel
  cases mv with
  | @mk D σ σ' q q' B N l z fit offer act after fresh =>
    by_cases cont : ∃ i x p o, l = .cont i x p o
    · obtain ⟨i, x, p, o, rfl⟩ := cont
      have out := FMap.mem_dom_of_eq_some act.cont_out
      obtain rfl := only _ out
      have no := FMap.not_mem_dom_iff.mp (fun h => Finset.disjoint_left.mp fit.out h out)
      cases act
      exact .inl ⟨Finset.mem_union_left _ (Finset.mem_union_left _ id), no, FMap.val_erase_self _ _⟩
    push Not at cont
    obtain ⟨τ', mv', un'⟩ := act.unret un cont
    obtain ⟨l', ρ', edge, pr', hr⟩ := mv'.rel pr
    obtain ⟨z', hf'⟩ := after
    refine .inr ⟨ρ', ⟨τ', un', pr'⟩,
      EMove.mk (pr.fitsAt (un.fitsAt fit)) ?_ edge ⟨z', pr'.fitsAt (un'.fitsAt hf')⟩ fresh⟩
    rcases q with ⟨q, b₀⟩
    rcases q' with ⟨q', b₁⟩
    obtain ⟨move, fl, _⟩ := offer
    refine ⟨?_, fl, fun _ _ _ _ eq => (LRel.not_cont (eq ▸ hr.flip)).elim⟩
    rcases move with ⟨m, f⟩ | ⟨l₀, a, h⟩
    · left
      refine ⟨?_, f⟩
      cases m with
      | thr a h => exact .thr (labels hr a) h
      | resume => exact (cont _ _ _ _ rfl).elim
    exact .inr ⟨l₀, labels hr a, h⟩

theorem held_reach {ρ : Scene A (Y ⊕ Z)}
    (kn : Known (gate E c) u.1 u.2.1 u.2.2) (id : t ∈ u.1)
    (only : ∀ w, (system (gate E c)).Reach u w → ∀ s ∈ w.2.1.out.dom, s = t)
    (rel : Held b u.2.1 ρ) (path : (system (gate E c)).Reach u v) (out : t ∈ v.2.1.out.dom) :
    ∃ ρ', Held b v.2.1 ρ' ∧ (system (gate E d)).Reach (u.1, ρ, u.2.2) (v.1, ρ', v.2.2) := by
  suffices aux : Gone t v ∨ ∃ ρ', Held b v.2.1 ρ' ∧
      (system (gate E d)).Reach (u.1, ρ, u.2.2) (v.1, ρ', v.2.2) from
    aux.resolve_left (fun gone => FMap.not_mem_dom_iff.mpr gone.2.2 out)
  clear out
  induction path with
  | refl => exact .inr ⟨_, rel, .refl _⟩
  | tail path edge ih =>
    rcases ih with gone | ⟨_, rel, visit⟩
    · exact .inl (gone.reach (.single edge))
    rcases edge with st | ⟨_, mv⟩
    · obtain ⟨_, hold, next⟩ := held_step (d := d) (Known.reach Heap.w1 path kn) rel st
      exact .inr ⟨_, hold, visit.trans next⟩
    rcases held_move (d := d) (reach_names path id) (only _ path) rel mv with bad | ⟨_, hold, next⟩
    · exact .inl bad
    exact .inr ⟨_, hold, visit.trans (.move next)⟩

end
end SSA.LoopConversion.SilentTransfer.Proofs.Multiple
