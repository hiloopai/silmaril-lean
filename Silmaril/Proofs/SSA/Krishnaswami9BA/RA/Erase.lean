module

public import Silmaril.SSA.Krishnaswami9BA.RA.Erase.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Erase.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

namespace Views

variable {𝔸 : Type} {𝒱 𝒲 𝒰 : Views 𝔸}

variable [DecidableEq 𝔸]

theorem Same.proof_setView (h : 𝒱.Same 𝒲) (i : Thr 𝔸) (V : RA.View 𝔸) :
    (𝒱.setView i V).Same (𝒲.setView i V) :=
  ⟨fun j => by
    by_cases hj : j = i
    · rw [hj, view_setView_self, view_setView_self]
    · rw [view_setView_of_ne _ hj, view_setView_of_ne _ hj, h.1 j],
  fun ℓ => by rw [lock_setView, lock_setView, h.2 ℓ]⟩

theorem Same.proof_dropThr (h : 𝒱.Same 𝒲) (a : 𝔸) : (𝒱.dropThr a).Same (𝒲.dropThr a) :=
  ⟨fun j => by
    by_cases hj : j = Sum.inl a
    · rw [hj, view_dropThr_self, view_dropThr_self]
    · rw [view_dropThr_of_ne _ hj, view_dropThr_of_ne _ hj, h.1 j],
  fun ℓ => by rw [lock_dropThr, lock_dropThr, h.2 ℓ]⟩

theorem Same.proof_setLock (h : 𝒱.Same 𝒲) (ℓ : 𝔸) (V : RA.View 𝔸) :
    (𝒱.setLock ℓ V).Same (𝒲.setLock ℓ V) :=
  ⟨fun j => by rw [view_setLock, view_setLock, h.1 j],
  fun ℓ' => by
    by_cases hl : ℓ' = ℓ
    · rw [hl, lock_setLock_self, lock_setLock_self]
    · rw [lock_setLock_of_ne _ hl, lock_setLock_of_ne _ hl, h.2 ℓ']⟩

theorem Same.proof_dropLock (h : 𝒱.Same 𝒲) (ℓ : 𝔸) : (𝒱.dropLock ℓ).Same (𝒲.dropLock ℓ) :=
  ⟨fun j => by rw [view_dropLock, view_dropLock, h.1 j],
  fun ℓ' => by
    by_cases hl : ℓ' = ℓ
    · rw [hl, lock_dropLock_self, lock_dropLock_self]
    · rw [lock_dropLock_of_ne _ hl, lock_dropLock_of_ne _ hl, h.2 ℓ']⟩

theorem proof_same_setView_self (𝒱 : Views 𝔸) (i : Thr 𝔸) : (𝒱.setView i (𝒱.view i)).Same 𝒱 :=
  ⟨fun j => by
    by_cases hj : j = i
    · rw [hj, view_setView_self]
    · rw [view_setView_of_ne _ hj],
  fun ℓ => lock_setView 𝒱 i _ ℓ⟩

theorem Same.proof_fork (h : 𝒱.Same 𝒲) (i : Thr 𝔸) (a : 𝔸) :
    (𝒱.setView (Sum.inl a) (𝒱.view i)).Same (𝒲.setView (Sum.inl a) (𝒲.view i)) := by
  rw [h.1 i]
  exact h.proof_setView _ _

theorem Same.proof_join (h : 𝒱.Same 𝒲) (i : Thr 𝔸) (a : 𝔸) :
    ((𝒱.setView i (𝒱.view i ⊔ 𝒱.view (Sum.inl a))).dropThr a).Same
      ((𝒲.setView i (𝒲.view i ⊔ 𝒲.view (Sum.inl a))).dropThr a) := by
  rw [h.1 i, h.1 (Sum.inl a)]
  exact (h.proof_setView _ _).proof_dropThr a

theorem Same.proof_store (h : 𝒱.Same 𝒲) (i : Thr 𝔸) (ℓ : 𝔸) :
    (𝒱.setLock ℓ (𝒱.view i)).Same (𝒲.setLock ℓ (𝒲.view i)) := by
  rw [h.1 i]
  exact h.proof_setLock _ _

theorem Same.proof_take (h : 𝒱.Same 𝒲) (i : Thr 𝔸) (ℓ : 𝔸) :
    ((𝒱.setView i (𝒱.view i ⊔ 𝒱.lock ℓ)).dropLock ℓ).Same
      ((𝒲.setView i (𝒲.view i ⊔ 𝒲.lock ℓ)).dropLock ℓ) := by
  rw [h.1 i, h.2 ℓ]
  exact (h.proof_setView _ _).proof_dropLock ℓ

end Views

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {MR : Machine 𝔸 (S.withView 𝔸) Mem} {X : Type} [Nominal 𝔸 X] {G : S.Kind → Prop}

section Quiet

variable {c c' c'' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}

theorem RQuiet.proof_trans (h : RQuiet MR c m c') (h' : RQuiet MR c' m c'') : RQuiet MR c m c'' := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact .step hs (ih h')

theorem RQuiet.proof_exitsV {x : X} {V : RA.View 𝔸} (h : RQuiet MR c m c')
    (hex : RPoolExitsV MR c' m B x V m') : RPoolExitsV MR c m B x V m' := by
  induction h with
  | refl => exact hex
  | step hs _ ih =>
    have := RPoolExitsV.step hs (ih hex)
    rwa [Finset.empty_union] at this

theorem RQuiet.proof_reaches (h : RQuiet MR c m c') : RPoolReaches MR c m c' m := by
  induction h with
  | refl => exact .refl _ _
  | step hs _ ih => exact .step hs ih

theorem RQuiet.proof_faults (h : RQuiet MR c m c') (hf : RPoolFaults MR c' m) : RPoolFaults MR c m := by
  induction h with
  | refl => exact hf
  | step hs _ ih =>
    obtain ⟨c'', m'', hr, hf'⟩ := ih hf
    exact ⟨c'', m'', .step hs hr, hf'⟩

end Quiet

namespace RErases

variable {σ τ : St 𝔸 S X} {𝒱 𝒲 : Views 𝔸} {c d c' d' : St 𝔸 S X × Views 𝔸} {m m' : Mem}
  {B : Finset 𝔸}

theorem proof_step_left (hG : RStutters MR G) (h : RErases G (σ, 𝒱) (τ, 𝒲))
    (hs : RPoolStep MR (σ, 𝒱) m B c' m') (hB : Disjoint B (supp τ))
    (hB' : Disjoint B (supp 𝒲)) :
    (ObStep G σ c'.1 ∧ RErases G c' (τ, 𝒲) ∧ m' = m ∧ B = ∅) ∨
      ∃ d', RPoolStep MR (τ, 𝒲) m B d' m' ∧ RErases G c' d' := by
  obtain ⟨(h : PErases G σ τ), (hV : 𝒱.Same 𝒲)⟩ := h
  cases hs with
  | @base _ _ i k v κ _ _ _ b V' ht hact hd hd' =>
    obtain ⟨t', ht', he⟩ := h.right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    have hsb := hasSupp_sub (St.hasSupp_tree ht) b
    by_cases hk : G k
    · obtain ⟨rfl, rfl, rfl⟩ := hG.same k v _ _ _ b V' _ hk hact
      exact Or.inl ⟨⟨i, k, v, κ, b, hk, ht, rfl⟩, ⟨h.setTree_left hi hsb fun t'' e => by
        rw [ht'] at e
        obtain rfl := Option.some.inj e
        exact he.of_ob (show obAct 𝔸 S G ⟨.inl k, v⟩ from hk) b,
        (Views.proof_same_setView_self 𝒱 i).trans hV⟩, rfl, rfl⟩
    · obtain ⟨κ', rfl, hκ⟩ := he.of_node (show ¬ obAct 𝔸 S G ⟨.inl k, v⟩ from hk)
      have hact' : MR.ActStep (⟨k, (v, 𝒲.view i)⟩ : (S.withView 𝔸).Act) m B (b, V') m' := by
        rw [← hV.1 i]
        exact hact
      exact Or.inr ⟨_, RPoolStep.base ht' hact' hB hB',
        h.setTree hi hsb (hasSupp_sub (St.hasSupp_tree ht') b) (hκ b), hV.proof_setView i V'⟩
  | @fork _ _ i κ _ a ht ha ha' haw =>
    obtain ⟨t', ht', he⟩ := h.right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (not_obAct_inr G _ _)
    exact Or.inr ⟨_, RPoolStep.fork ht' (Finset.disjoint_singleton_left.1 hB)
      (Finset.disjoint_singleton_left.1 hB') haw,
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).addThr a (hasSupp_sub (St.hasSupp_tree ht) _)
        (hasSupp_sub (St.hasSupp_tree ht') _) (hκ _), hV.proof_fork i a⟩
  | @join _ _ i a κ _ ht hj =>
    obtain ⟨t', ht', he⟩ := h.right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (not_obAct_inr G _ _)
    exact Or.inr ⟨_, RPoolStep.join ht' (h.joinReady hj),
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).dropThr a, hV.proof_join i a⟩
  | @detach _ _ i a κ _ ht hj =>
    obtain ⟨t', ht', he⟩ := h.right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (not_obAct_inr G _ _)
    have ha : Sum.inl a ∈ (σ.setTree i (κ PUnit.unit)).threads := by
      rw [St.threads_setTree]
      obtain ⟨e, he⟩ := hj
      exact St.mem_threads.2 ⟨e.1, by rw [St.tree_inl, he]; rfl⟩
    exact Or.inr ⟨_, RPoolStep.detach ht' (h.joinable_iff.1 hj),
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).detach ha, hV⟩
  | @newlock _ _ i κ _ ℓ ht hl hl' hlw =>
    obtain ⟨t', ht', he⟩ := h.right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (not_obAct_inr G _ _)
    exact Or.inr ⟨_, RPoolStep.newlock ht' (Finset.disjoint_singleton_left.1 hB)
      (Finset.disjoint_singleton_left.1 hB') hlw,
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).setLock ℓ _, hV.proof_store i ℓ⟩
  | @acquire _ _ i ℓ κ _ ht hl =>
    obtain ⟨t', ht', he⟩ := h.right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (not_obAct_inr G _ _)
    exact Or.inr ⟨_, RPoolStep.acquire ht' (h.lk ▸ hl),
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).setLock ℓ _, hV.proof_take i ℓ⟩
  | @release _ _ i ℓ κ _ ht hl =>
    obtain ⟨t', ht', he⟩ := h.right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (not_obAct_inr G _ _)
    exact Or.inr ⟨_, RPoolStep.release ht' (h.lk ▸ hl),
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).setLock ℓ _, hV.proof_store i ℓ⟩
  | @destroy _ _ i ℓ κ _ ht hl =>
    obtain ⟨t', ht', he⟩ := h.right ht
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    obtain ⟨κ', rfl, hκ⟩ := he.of_node (not_obAct_inr G _ _)
    exact Or.inr ⟨_, RPoolStep.destroy ht' (h.lk ▸ hl),
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).dropLock ℓ, hV.proof_take i ℓ⟩

theorem proof_step_right (h : RErases G (σ, 𝒱) (τ, 𝒲)) (hset : Settled G σ τ)
    (hs : RPoolStep MR (τ, 𝒲) m B d' m') (hB : Disjoint B (supp σ))
    (hB' : Disjoint B (supp 𝒱)) :
    ∃ c', RPoolStep MR (σ, 𝒱) m B c' m' ∧ RErases G c' d' := by
  obtain ⟨(h : PErases G σ τ), (hV : 𝒱.Same 𝒲)⟩ := h
  have key : ∀ {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
      {κ' : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}, τ.tree i = some (Tree.node a κ') →
      i ∈ σ.threads ∧ ∃ κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X,
        σ.tree i = some (Tree.node a κ) ∧ ∀ b, Tree.Erases (obAct 𝔸 S G) (κ b) (κ' b) := by
    intro i a κ' ht'
    obtain ⟨t, ht, he⟩ := h.left ht'
    obtain ⟨-, κ, rfl, hκ⟩ :=
      he.eq_node (hset i t _ ht ht' fun e => Tree.bot_ne_node a κ' e.symm)
    exact ⟨St.mem_threads.2 ⟨_, ht⟩, κ, ht, hκ⟩
  cases hs with
  | @base _ _ i k v κ' _ _ _ b V' ht' hact hd hd' =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    have hact' : MR.ActStep (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m B (b, V') m' := by
      rw [hV.1 i]
      exact hact
    exact ⟨_, RPoolStep.base ht hact' hB hB',
      h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) b) (hasSupp_sub (St.hasSupp_tree ht') b)
        (hκ b), hV.proof_setView i V'⟩
  | @fork _ _ i κ' _ a ht' ha ha' haw =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, RPoolStep.fork ht (Finset.disjoint_singleton_left.1 hB)
      (Finset.disjoint_singleton_left.1 hB') haw,
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).addThr a (hasSupp_sub (St.hasSupp_tree ht) _)
        (hasSupp_sub (St.hasSupp_tree ht') _) (hκ _), hV.proof_fork i a⟩
  | @join _ _ i a κ' _ ht' hj =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, RPoolStep.join ht (h.joinReady_left hset hj),
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).dropThr a, hV.proof_join i a⟩
  | @detach _ _ i a κ' _ ht' hj =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    have hj' := h.joinable_iff.2 hj
    have ha : Sum.inl a ∈ (σ.setTree i (κ PUnit.unit)).threads := by
      rw [St.threads_setTree]
      obtain ⟨e, he⟩ := hj'
      exact St.mem_threads.2 ⟨e.1, by rw [St.tree_inl, he]; rfl⟩
    exact ⟨_, RPoolStep.detach ht hj',
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).detach ha, hV⟩
  | @newlock _ _ i κ' _ ℓ ht' hl hl' hlw =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, RPoolStep.newlock ht (Finset.disjoint_singleton_left.1 hB)
      (Finset.disjoint_singleton_left.1 hB') hlw,
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).setLock ℓ _, hV.proof_store i ℓ⟩
  | @acquire _ _ i ℓ κ' _ ht' hl =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, RPoolStep.acquire ht (h.lk ▸ hl),
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).setLock ℓ _, hV.proof_take i ℓ⟩
  | @release _ _ i ℓ κ' _ ht' hl =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, RPoolStep.release ht (h.lk ▸ hl),
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).setLock ℓ _, hV.proof_store i ℓ⟩
  | @destroy _ _ i ℓ κ' _ ht' hl =>
    obtain ⟨hi, κ, ht, hκ⟩ := key ht'
    exact ⟨_, RPoolStep.destroy ht (h.lk ▸ hl),
      (h.setTree hi (hasSupp_sub (St.hasSupp_tree ht) _) (hasSupp_sub (St.hasSupp_tree ht') _)
        (hκ _)).dropLock ℓ, hV.proof_take i ℓ⟩

theorem proof_fault_left (h : RErases G (σ, 𝒱) (τ, 𝒲)) (hset : Settled G σ τ)
    (hf : RPoolFault MR (τ, 𝒲) m) : RPoolFault MR (σ, 𝒱) m := by
  obtain ⟨(h : PErases G σ τ), (hV : 𝒱.Same 𝒲)⟩ := h
  have key : ∀ {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
      {κ' : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}, τ.tree i = some (Tree.node a κ') →
      ∃ κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X, σ.tree i = some (Tree.node a κ) := by
    intro i a κ' ht'
    obtain ⟨t, ht, he⟩ := h.left ht'
    obtain ⟨-, κ, rfl, -⟩ :=
      he.eq_node (hset i t _ ht ht' fun e => Tree.bot_ne_node a κ' e.symm)
    exact ⟨κ, ht⟩
  cases hf with
  | @base _ _ i k v κ' _ ht' hstep =>
    obtain ⟨κ, ht⟩ := key ht'
    refine .base ht ?_
    rw [hV.1 i]
    exact hstep
  | join ht' hj =>
    obtain ⟨κ, ht⟩ := key ht'
    exact .join ht fun hj' => hj (h.joinable_iff.1 hj')
  | detach ht' hj =>
    obtain ⟨κ, ht⟩ := key ht'
    exact .detach ht fun hj' => hj (h.joinable_iff.1 hj')
  | acquire ht' hl =>
    obtain ⟨κ, ht⟩ := key ht'
    exact .acquire ht (h.lk ▸ hl)
  | release ht' hl =>
    obtain ⟨κ, ht⟩ := key ht'
    exact .release ht (h.lk ▸ hl)
  | destroy ht' hl =>
    obtain ⟨κ, ht⟩ := key ht'
    exact .destroy ht (h.lk ▸ hl)

theorem proof_settle_thread (hG : RStutters MR G) {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (hfin : Tree.ObFin (obAct 𝔸 S G) t) :
    ∀ c : St 𝔸 S X × Views 𝔸, RErases G c d → ¬ RPoolFaults MR c m → c.1.tree i = some t →
      ∃ c', RQuiet MR c m c' ∧ RErases G c' d ∧ (∀ j, j ≠ i → c'.1.tree j = c.1.tree j) ∧
        ∃ t', c'.1.tree i = some t' ∧ ¬ Tree.IsOb (obAct 𝔸 S G) t' := by
  induction hfin with
  | @stop t hn => exact fun c h _ ht => ⟨c, .refl c m, h, fun _ _ => rfl, t, ht, hn⟩
  | @step a κ ha _ ih =>
    rintro ⟨σ, 𝒱⟩ h hnf ht
    have ht : σ.tree i = some (Tree.node a κ) := ht
    have h1 : PErases G σ d.1 := h.1
    obtain ⟨k | k, v⟩ := a
    swap
    · exact ha.elim
    have hne : MR.step (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m ≠ none :=
      fun e => hnf ⟨_, m, .refl _ m, .base ht e⟩
    obtain ⟨b, hact⟩ := hG.some k v (𝒱.view i) m ha hne
    have hs : RPoolStep MR (σ, 𝒱) m ∅ (σ.setTree i (κ b), 𝒱.setView i (𝒱.view i)) m :=
      RPoolStep.base ht hact (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    have hi : i ∈ σ.threads := St.mem_threads.2 ⟨_, ht⟩
    have hsb := hasSupp_sub (St.hasSupp_tree ht) b
    have h' : RErases G (σ.setTree i (κ b), 𝒱.setView i (𝒱.view i)) d :=
      ⟨h1.setTree_left hi hsb fun t' ht' => by
        obtain ⟨t'', ht'', he⟩ := h1.right ht
        rw [ht''] at ht'
        obtain rfl := Option.some.inj ht'
        exact he.of_ob ha b, (Views.proof_same_setView_self 𝒱 i).trans h.2⟩
    obtain ⟨c', hq, hp, hoth, hthis⟩ :=
      ih b _ h' (not_faults_step hnf hs) (St.tree_setTree_self hi hsb)
    exact ⟨c', .step hs hq, hp,
      fun j hj => (hoth j hj).trans (St.tree_setTree_of_ne hj _), hthis⟩

theorem proof_settle (hG : RStutters MR G) (h : RErases G c d) (hnf : ¬ RPoolFaults MR c m) :
    ∃ c', RQuiet MR c m c' ∧ RErases G c' d ∧ Settled G c'.1 d.1 := by
  have key : ∀ s : Finset (Thr 𝔸), ∃ c', RQuiet MR c m c' ∧ RErases G c' d ∧
      ∀ i ∈ s, ∀ t t', c'.1.tree i = some t → d.1.tree i = some t' → t' ≠ ⊥ →
        ¬ Tree.IsOb (obAct 𝔸 S G) t := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨c, .refl c m, h, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i s hi ih =>
      obtain ⟨c₁, hq, hp, hs⟩ := ih
      have hnf₁ : ¬ RPoolFaults MR c₁ m := fun hf => hnf (hq.proof_faults hf)
      by_cases hdone : ∀ t t', c₁.1.tree i = some t → d.1.tree i = some t' → t' ≠ ⊥ →
          ¬ Tree.IsOb (obAct 𝔸 S G) t
      · refine ⟨c₁, hq, hp, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hdone
        · exact hs j hj
      · obtain ⟨t, t', ht, ht', hne⟩ :
            ∃ t t', c₁.1.tree i = some t ∧ d.1.tree i = some t' ∧ t' ≠ ⊥ := by
          by_contra hc
          exact hdone fun t t' ht ht' hne => (hc ⟨t, t', ht, ht', hne⟩).elim
        obtain ⟨c₂, hq₂, hp₂, hoth, u, hu, hn⟩ :=
          proof_settle_thread hG ((hp.1.tree i t t' ht ht').fin hne) c₁ hp hnf₁ ht
        refine ⟨c₂, hq.proof_trans hq₂, hp₂, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · intro v v' hv _ _
          rw [hu] at hv
          obtain rfl := Option.some.inj hv
          exact hn
        · have hne' : j ≠ i := fun e => hi (e ▸ hj)
          intro v v' hv
          rw [hoth j hne'] at hv
          exact hs j hj v v' hv
  obtain ⟨c', hq, hp, hs⟩ := key d.1.threads
  exact ⟨c', hq, hp, fun i t t' ht ht' => hs i (St.mem_threads.2 ⟨t', ht'⟩) t t' ht ht'⟩

open Machine in
/-- A chain of steps of the second pool, some of them no step, to a state that is done. -/
private theorem exitsV_of_chain_right {a a₁ : (St 𝔸 S X × Views 𝔸) × Mem} {B : Finset 𝔸}
    (h : Chain (fun (a : (St 𝔸 S X × Views 𝔸) × Mem) B a' => (a' = a ∧ B = ∅) ∨
      RPoolStep MR a.1 a.2 B a'.1 a'.2) a B a₁) {x : X} (hx : a₁.1.1.Done x) :
    RPoolExitsV MR a.1 a.2 B x (a₁.1.2.view Thr.main) a₁.2 := by
  induction h with
  | refl a => exact .done hx
  | step hT _ ih =>
    rcases hT with ⟨rfl, rfl⟩ | hs
    · rw [Finset.empty_union]
      exact ih hx
    · exact .step hs (ih hx)

open Machine in
/-- A chain of steps of the first pool, each followed by ghost steps, to a state that is done. -/
private theorem exitsV_of_chain_left {a a₁ : (St 𝔸 S X × Views 𝔸) × Mem} {B : Finset 𝔸}
    (h : Chain (fun (a : (St 𝔸 S X × Views 𝔸) × Mem) B a' => ∃ c₁,
      RPoolStep MR a.1 a.2 B c₁ a'.2 ∧ RQuiet MR c₁ a'.2 a'.1) a B a₁) {x : X}
    (hx : a₁.1.1.Done x) : RPoolExitsV MR a.1 a.2 B x (a₁.1.2.view Thr.main) a₁.2 := by
  induction h with
  | refl a => exact .done hx
  | step hT _ ih =>
    obtain ⟨c₁, hs, hq⟩ := hT
    exact .step hs (hq.proof_exitsV (ih hx))

theorem proof_exitsV_right (hE : MR.Equivariant) (hG : RStutters MR G) (h : RErases G c d) {x : X}
    {V : RA.View 𝔸} (hex : RPoolExitsV MR c m B x V m') :
    ∃ B₁ x₁ V₁ m₁, RPoolExitsV MR d m B₁ x₁ V₁ m₁ ∧
      Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) := by
  obtain ⟨B₁, x₁, m₁, c₁, a₁, hch, ⟨hp₁, hm₁⟩, hdone, heq⟩ :=
    RPoolExitsV.chain hE
      (Rl := fun c m (a : (St 𝔸 S X × Views 𝔸) × Mem) => RErases G c a.1 ∧ a.2 = m)
      (fun a => supp a.1.1 ∪ supp a.1.2)
      (fun a B a' => (a' = a ∧ B = ∅) ∨ RPoolStep MR a.1 a.2 B a'.1 a'.2)
      (by
        rintro ⟨σ, 𝒱⟩ m ⟨⟨τ, 𝒲⟩, _⟩ B c' m' ⟨hp, rfl⟩ hs hd
        rcases hp.proof_step_left hG hs (hd.mono_right Finset.subset_union_left)
          (hd.mono_right Finset.subset_union_right) with ⟨-, hp', rfl, rfl⟩ | ⟨d', hs', hp'⟩
        · exact ⟨((τ, 𝒲), _), Or.inl ⟨rfl, rfl⟩, hp', rfl⟩
        · exact ⟨(d', m'), Or.inr hs', hp', rfl⟩)
      hex (a := (d, m)) ⟨h, rfl⟩
  subst hm₁
  refine ⟨B₁, x₁, _, a₁.2, exitsV_of_chain_right hch (hp₁.1.done_right hdone), ?_⟩
  rw [heq, hp₁.2.1 Thr.main]

theorem proof_exitsV_left (hE : MR.Equivariant) (hG : RStutters MR G) (h : RErases G c d)
    (hnf : ¬ RPoolFaults MR c m) {x : X} {V : RA.View 𝔸} (hex : RPoolExitsV MR d m B x V m') :
    ∃ B₁ x₁ V₁ m₁, RPoolExitsV MR c m B₁ x₁ V₁ m₁ ∧
      Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) := by
  obtain ⟨c₀, hq₀, hp₀, hset₀⟩ := h.proof_settle hG hnf
  have hnf₀ : ¬ RPoolFaults MR c₀ m := fun hf => hnf (hq₀.proof_faults hf)
  obtain ⟨B₁, x₁, m₁, d₁, a₁, hch, ⟨hp₁, hset₁, hm₁, -⟩, hdone, heq⟩ :=
    RPoolExitsV.chain hE
      (Rl := fun d m (a : (St 𝔸 S X × Views 𝔸) × Mem) =>
        RErases G a.1 d ∧ Settled G a.1.1 d.1 ∧ a.2 = m ∧ ¬ RPoolFaults MR a.1 a.2)
      (fun a => supp a.1.1 ∪ supp a.1.2)
      (fun a B a' => ∃ c₁, RPoolStep MR a.1 a.2 B c₁ a'.2 ∧ RQuiet MR c₁ a'.2 a'.1)
      (by
        rintro ⟨τ, 𝒲⟩ m ⟨⟨σ, 𝒱⟩, _⟩ B d' m' ⟨hp, hset, rfl, hnf⟩ hs hd
        obtain ⟨c₁, hs₁, hp₁⟩ := hp.proof_step_right hset hs
          (hd.mono_right Finset.subset_union_left) (hd.mono_right Finset.subset_union_right)
        have hnf₁ := not_faults_step hnf hs₁
        obtain ⟨c₂, hq, hp₂, hset₂⟩ := hp₁.proof_settle hG hnf₁
        exact ⟨(c₂, m'), ⟨c₁, hs₁, hq⟩, hp₂, hset₂, rfl, fun hf => hnf₁ (hq.proof_faults hf)⟩)
      hex (a := (c₀, m)) ⟨hp₀, hset₀, rfl, hnf₀⟩
  subst hm₁
  refine ⟨B₁, x₁, _, a₁.2,
    hq₀.proof_exitsV (exitsV_of_chain_left hch (hp₁.1.done_left hset₁ hdone)), ?_⟩
  rw [heq, ← hp₁.2.1 Thr.main]

theorem proof_faults_left (hE : MR.Equivariant) (hG : RStutters MR G) :
    ∀ (n : ℕ) (c d : St 𝔸 S X × Views 𝔸) (m : Mem), RErases G c d → RPoolFaultsIn MR n d m →
      RPoolFaults MR c m
  | 0, c, d, m, h, hf => by
    by_cases hnf : RPoolFaults MR c m
    · exact hnf
    obtain ⟨⟨σ₀, 𝒱₀⟩, hq, hp, hset⟩ := h.proof_settle hG hnf
    obtain ⟨τ, 𝒲⟩ := d
    exact hq.proof_faults ⟨_, m, .refl _ m, hp.proof_fault_left hset hf⟩
  | n + 1, c, d, m, h, hf => by
    by_cases hnf : RPoolFaults MR c m
    · exact hnf
    obtain ⟨⟨σ₀, 𝒱₀⟩, hq, hp, hset⟩ := h.proof_settle hG hnf
    obtain ⟨τ, 𝒲⟩ := d
    obtain ⟨B, d', m', hs, hd, hn⟩ := hf.avoid hE (supp σ₀ ∪ supp 𝒱₀)
    obtain ⟨c₁, hs₁, hp₁⟩ := hp.proof_step_right hset hs (hd.mono_right Finset.subset_union_left)
      (hd.mono_right Finset.subset_union_right)
    obtain ⟨c₂, m₂, hr, hf₂⟩ := proof_faults_left hE hG n c₁ d' m' hp₁ hn
    exact hq.proof_faults ⟨c₂, m₂, .step hs₁ hr, hf₂⟩

theorem proof_diverges_right (hE : MR.Equivariant) (hG : RStutters MR G) (h : RErases G c d)
    (hd : RPoolDiverges MR c m) : RPoolDiverges MR d m := by
  refine ⟨fun d m => ∃ c : St 𝔸 S X × Views 𝔸, RErases G c d ∧ RPoolDiverges MR c m,
    ⟨c, h, hd⟩, ?_⟩
  rintro ⟨τ, 𝒲⟩ m ⟨⟨σ, 𝒱⟩, h, hd⟩
  by_cases hb : ∃ i, τ.tree i = some ⊥
  · exact Or.inl hb
  refine Or.inr ?_
  have hacc : Acc (fun σ' σ : St 𝔸 S X => ObStep G σ σ') σ := acc_obStep fun i t ht => by
    have h1 : PErases G σ τ := h.1
    obtain ⟨t', ht', he⟩ := h1.right ht
    exact he.fin fun e => hb ⟨i, e ▸ ht'⟩
  induction hacc generalizing 𝒱 with
  | intro σ _ ih =>
    have h1 : PErases G σ τ := h.1
    rcases hd.step_avoid hE (supp τ ∪ supp 𝒲) with ⟨i, hi⟩ | ⟨B, ⟨σ', 𝒱'⟩, m', hs, hB, hd'⟩
    · obtain ⟨t', ht', he⟩ := h1.right hi
      exact (hb ⟨i, he.of_bot ▸ ht'⟩).elim
    · rcases h.proof_step_left hG hs (hB.mono_right Finset.subset_union_left)
        (hB.mono_right Finset.subset_union_right) with ⟨hob, h', rfl, -⟩ | ⟨d', hs', h'⟩
      · exact ih σ' hob 𝒱' h' hd'
      · exact ⟨B, d', m', hs', (σ', 𝒱'), h', hd'⟩

theorem proof_diverges_left (hE : MR.Equivariant) (hG : RStutters MR G) (h : RErases G c d)
    (hnf : ¬ RPoolFaults MR c m) (hd : RPoolDiverges MR d m) : RPoolDiverges MR c m := by
  refine ⟨fun c m => ∃ d : St 𝔸 S X × Views 𝔸, RErases G c d ∧ ¬ RPoolFaults MR c m ∧
    RPoolDiverges MR d m, ⟨d, h, hnf, hd⟩, ?_⟩
  rintro ⟨σ, 𝒱⟩ m ⟨⟨τ, 𝒲⟩, h, hnf, hd⟩
  have h1 : PErases G σ τ := h.1
  by_cases hob : ∃ i t, σ.tree i = some t ∧ Tree.IsOb (obAct 𝔸 S G) t
  · obtain ⟨i, _, ht, ⟨k | k, v⟩, κ, hk, rfl⟩ := hob
    swap
    · exact hk.elim
    have hne : MR.step (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m ≠ none :=
      fun e => hnf ⟨_, m, .refl _ m, .base ht e⟩
    obtain ⟨b, hact⟩ := hG.some k v (𝒱.view i) m hk hne
    have hs : RPoolStep MR (σ, 𝒱) m ∅ (σ.setTree i (κ b), 𝒱.setView i (𝒱.view i)) m :=
      RPoolStep.base ht hact (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    refine Or.inr ⟨∅, _, m, hs, (τ, 𝒲), ⟨?_, (Views.proof_same_setView_self 𝒱 i).trans h.2⟩,
      not_faults_step hnf hs, hd⟩
    refine h1.setTree_left (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) b)
      fun t' ht' => ?_
    obtain ⟨t'', ht'', he⟩ := h1.right ht
    rw [ht''] at ht'
    obtain rfl := Option.some.inj ht'
    exact he.of_ob hk b
  · have hset : Settled G σ τ := fun i t _ ht _ _ hI => hob ⟨i, t, ht, hI⟩
    rcases hd.step_avoid hE (supp σ ∪ supp 𝒱) with ⟨i, hi⟩ | ⟨B, d', m', hs, hB, hd'⟩
    · obtain ⟨t, ht, he⟩ := h1.left hi
      refine Or.inl ⟨i, ?_⟩
      show σ.tree i = some ⊥
      rw [ht, he.eq_bot fun hI => hob ⟨i, t, ht, hI⟩]
    · obtain ⟨c', hs', h'⟩ := h.proof_step_right hset hs (hB.mono_right Finset.subset_union_left)
        (hB.mono_right Finset.subset_union_right)
      exact Or.inr ⟨B, c', m', hs', d', h', not_faults_step hnf hs', hd'⟩

theorem proof_stuck_left (h : RErases G (σ, 𝒱) (τ, 𝒲)) (hset : Settled G σ τ)
    (hb : ∀ i, τ.tree i ≠ some ⊥) (hs : RPoolStuck9BA MR (τ, 𝒲) m) : RPoolStuck9BA MR (σ, 𝒱) m := by
  obtain ⟨(h : PErases G σ τ), (hV : 𝒱.Same 𝒲)⟩ := h
  -- no thread of the first pool is at a ghost node
  have hno : ∀ i t, σ.tree i = some t → ¬ Tree.IsOb (obAct 𝔸 S G) t := fun i t ht => by
    obtain ⟨t', ht', -⟩ := h.right ht
    exact hset i t t' ht ht' fun e => hb i (e ▸ ht')
  rcases hs with ⟨hnd, hne⟩ | ⟨i, k, v, κ', ht', hstep⟩
  · refine Or.inl ⟨fun ⟨x, hx⟩ => hnd ⟨x, h.done_right hx⟩,
      fun i hi => hne i (?_ : τ.Enabled i)⟩
    obtain ⟨t, ht, hen, hacq, hjoin⟩ : σ.Enabled i := hi
    obtain ⟨t', ht', he⟩ := h.right ht
    have hn := hno i t ht
    refine ⟨t', ht', fun hE => hen (he.ended_left hn hE), fun ℓ κ' e => ?_, fun a κ' e => ?_⟩
    · subst e
      obtain ⟨-, κ, rfl, -⟩ := he.eq_node hn
      have h1 := hacq ℓ κ rfl
      rw [h.lk] at h1
      exact h1
    · subst e
      obtain ⟨-, κ, rfl, -⟩ := he.eq_node hn
      intro hw
      obtain ⟨hm, u', hu', hnE⟩ := St.joinWait_iff.1 hw
      obtain ⟨u, hu, heu⟩ := h.left hu'
      exact hjoin a κ rfl
        (St.joinWait_iff.2 ⟨(h.mode a).trans hm, u, hu, fun hE => hnE (heu.ended hE)⟩)
  · obtain ⟨t, ht, he⟩ := h.left ht'
    obtain ⟨-, κ, rfl, -⟩ := he.eq_node (hno i t ht)
    refine Or.inr ⟨i, k, v, κ, ht, ?_⟩
    show MR.step (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m = some ∅
    rw [hV.1 i]
    exact hstep

theorem proof_deadlocks_left (hE : MR.Equivariant) (hG : RStutters MR G) :
    ∀ (n : ℕ) (c d : St 𝔸 S X × Views 𝔸) (m : Mem), RErases G c d → ¬ RPoolFaults MR c m →
      RPoolDeadlocksIn MR n d m → RPoolDeadlocks9BA MR c m ∨ RPoolDiverges MR c m
  | 0, c, d, m, h, hnf, hs => by
    obtain ⟨⟨σ₀, 𝒱₀⟩, hq, hp, hset⟩ := h.proof_settle hG hnf
    obtain ⟨τ, 𝒲⟩ := d
    by_cases hb : ∃ i, τ.tree i = some ⊥
    · exact Or.inr (h.proof_diverges_left hE hG hnf
        ⟨fun c _ => ∃ i, c.1.tree i = some ⊥, hb, fun _ _ h => Or.inl h⟩)
    · exact Or.inl ⟨_, m, hq.proof_reaches, hp.proof_stuck_left hset (fun i e => hb ⟨i, e⟩) hs⟩
  | n + 1, c, d, m, h, hnf, hs => by
    obtain ⟨⟨σ₀, 𝒱₀⟩, hq, hp, hset⟩ := h.proof_settle hG hnf
    obtain ⟨τ, 𝒲⟩ := d
    obtain ⟨B, d', m', hs', hd, hn⟩ := hs.avoid hE (supp σ₀ ∪ supp 𝒱₀)
    obtain ⟨c₁, hs₁, hp₁⟩ := hp.proof_step_right hset hs' (hd.mono_right Finset.subset_union_left)
      (hd.mono_right Finset.subset_union_right)
    have hnf₀ : ¬ RPoolFaults MR (σ₀, 𝒱₀) m := fun hf => hnf (hq.proof_faults hf)
    have hr : RPoolReaches MR c m c₁ m' := hq.proof_reaches.trans (.step hs₁ (.refl _ _))
    rcases proof_deadlocks_left hE hG n c₁ d' m' hp₁ (not_faults_step hnf₀ hs₁) hn with hdl | hdv
    · exact Or.inl (hdl.of_reaches hr)
    · exact Or.inr (hdv.of_reaches hr)

open Classical in
theorem proof_outR_eq (hE : MR.Equivariant) (hG : RStutters MR G) (h : RErases G c d)
    (hnf : ¬ RPoolFaults MR c m) : outR MR c m = outR MR d m ∧ ¬ RPoolFaults MR d m := by
  have hnfd : ¬ RPoolFaults MR d m := fun hf => by
    obtain ⟨n, hn⟩ := hf.faultsIn
    exact hnf (proof_faults_left hE hG n c d m h hn)
  refine ⟨?_, hnfd⟩
  unfold outR
  rw [RA.ifn hnf, RA.ifn hnfd]
  refine congrArg some (Set.ext fun o => ⟨?_, ?_⟩)
  · rintro (⟨B, x, m', hex, rfl⟩ | ⟨hdiv, rfl⟩)
    · obtain ⟨V, hV⟩ := hex.exitsV
      obtain ⟨B₁, x₁, V₁, m₁, hex', e⟩ := h.proof_exitsV_right hE hG hV
      exact Or.inl ⟨B₁, x₁, m₁, hex'.exits, congrArg some
        (congrArg (Res.map (fun y : X × RA.View 𝔸 × Mem => (y.1, y.2.2)) fun _ _ => rfl) e)⟩
    · exact Or.inr ⟨h.proof_diverges_right hE hG hdiv, rfl⟩
  · rintro (⟨B, x, m', hex, rfl⟩ | ⟨hdiv, rfl⟩)
    · obtain ⟨V, hV⟩ := hex.exitsV
      obtain ⟨B₁, x₁, V₁, m₁, hex', e⟩ := h.proof_exitsV_left hE hG hnf hV
      exact Or.inl ⟨B₁, x₁, m₁, hex'.exits, congrArg some
        (congrArg (Res.map (fun y : X × RA.View 𝔸 × Mem => (y.1, y.2.2)) fun _ _ => rfl) e)⟩
    · exact Or.inr ⟨h.proof_diverges_left hE hG hnf hdiv, rfl⟩

end RErases

end RAV

end SSA
