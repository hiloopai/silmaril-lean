module

public import Silmaril.Proofs.SSA.ThreadLaws.Close

/-! Simulate the scoped region in either branch, counting down the private stop and join. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

variable {Q : Fml} {c : Option (Tree (thrSigF 𝔸 Fml S).R X)}
  {d e : Tree (thrSigF 𝔸 Fml S).R X} {pc pp p g z : Part 𝔸 W Fml}
  {s : 𝔸} {B N : Finset 𝔸}
local notation "PoolCfg" => Cfg 𝔸 S W Fml X
local notation "SlotValue" => Option (Fml × ThrE (Part 𝔸 W Fml))
local notation "U" => sys M sem E

open Silmaril.SSA.ThreadLaws

variable {Y : Type} {f : Focus (Tree (thrSigF 𝔸 Fml S).R X)}
  {b : Tree (thrSigF 𝔸 Fml S).R Y} {k l : Y → Tree (thrSigF 𝔸 Fml S).R X}
  {n : ℕ} {x y : Part 𝔸 W Fml} {u v : Cfg 𝔸 S W Fml X}
  (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)

/-- The return of the active region enables only the private stop or join.
The index bounds the remaining private steps. -/
inductive Job (a : 𝔸) : ℕ → Focus Thread → (Y → Thread) → (Y → Thread) → Prop
  | before (r : Y → Thread) :
      Job a 2 (.parent (some Tree.stopT)) (fun y => awaitChild a (r y)) r
  | after (r : Y → Thread) : Job a 1 (.parent none) (fun y => awaitChild a (r y)) r
  | child (r : Thread) :
      Job a 2 (.child (awaitChild a r)) (fun _ => Tree.stopT) (fun _ => r)

inductive Together (M : Machine 𝔸 S W) (sem : Fml → Set Resource) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] : ℕ → Finset 𝔸 × PoolCfg × E.Q → Finset 𝔸 × PoolCfg × E.Q → Prop
  | same (u : Finset 𝔸 × PoolCfg × E.Q) : Together M sem E 0 u u
  | work {Y : Type} {n : ℕ} {f : Focus Thread} {b : Tree (thrSigF 𝔸 Fml S).R Y}
      {k l : Y → Thread} {x y p : Resource} {D : Finset 𝔸} {σ τ : PoolCfg} {q : E.Q}
      {t a : 𝔸} {Q : Fml} :
      Job a n f k l → Scoped b →
      Matched M sem E t a Q f (Tree.bind b k) (Tree.bind b l) x y p D σ τ q →
      Together M sem E n (D, σ, q) (D, τ, q)

local notation "Tw" => Together M sem E
local notation "Hm" => Matched M sem E t a Q f (Tree.bind b k) (Tree.bind b l) x y p D σ τ q

theorem together_after (h : Pair M sem E t a Q none (awaitChild a e) e pc pp p D σ τ q) :
    Tw 1 (D, σ, q) (D, τ, q) := by
  refine Together.work (.after (fun _ : Unit => e)) (.ret ()) (x := pp) (y := pc)
    (t := t) (a := a) (Q := Q) (p := p) ?_
  rw [Tree.ret_bind, Tree.ret_bind]
  exact h

include hW in
theorem finish_job (hj : Job a n f k l) (h : Hm) {r : Y} (hr : b = Tree.ret r) :
    ∃ v, (U).step (D, τ, q) v ∧ (U).SReach v (D, σ, q) := by
  rw [hr, Tree.ret_bind, Tree.ret_bind] at h
  cases hj with
  | after => exact ⟨_, h.give.1, .refl⟩
  | before | child =>
    obtain ⟨hs, h'⟩ := h.stop hW
    exact ⟨_, hs, Relation.ReflTransGen.single h'.give.1⟩

include hW hI in
theorem step_up (hj : Job a n f k l) (hb : Scoped b) (h : Hm)
    (hs : Step M sem σ (E.part q) s B N u) (hd : Disjoint B D) :
    ∃ m v₁ v', (U).step (D, τ, q) v₁ ∧ (U).SReach v₁ v' ∧ Tw m (D ∪ N, u, q) v' := by
  by_cases ht : s = t
  · subst s
    by_cases hr : ∃ r, b = Tree.ret r
    · obtain ⟨r, hr⟩ := hr
      obtain ⟨v, hv, hv'⟩ := finish_job hW hj h hr
      exact ⟨0, v, _, hv, hv'.tail (by_of_step h.known h.left.fits hs hd).step, .same _⟩
    have hn : b ≠ ⊥ := by
      intro he; rw [he, Tree.bot_bind, Tree.bot_bind] at h
      exact step_not_bot hs h.layout.1
    obtain ⟨_, _, _, _, hb', hs', h'⟩ := match_up hW hI h hb hn (fun r e => hr ⟨r, e⟩) hs hd
    exact ⟨n, _, _, (by_of_step h.large h.right.fits hs' hd).step, .refl, .work hj hb' h'⟩
  · have ha : s ≠ a := fun e => (absent h.small (Finset.notMem_erase _ _)).1 (e ▸ hs.mem_pool)
    obtain ⟨_, hs', h'⟩ := h.other_up hW hI hs hd ⟨ha, ht⟩
    exact ⟨n, _, _, (by_of_step h.large h.right.fits hs' hd).step, .refl, .work hj hb h'⟩

include hW in
theorem step_stop (h : Pair M sem E t a Q (some Tree.stopT) d e pc pp p D σ τ q)
    (hs : Step M sem τ (E.part q) a B N v) :
    N = ∅ ∧ Pair M sem E t a Q none d e pc pp p D σ v q := by
  obtain ⟨hn, rfl⟩ := stop_inv hs h.child h.running
  rw [h.stop_eq]
  exact ⟨hn, (h.stop hW).2⟩

include hW in
theorem private_down (hj : Job a n f k l) (hb : Scoped b) (h : Hm)
    (hs : Step M sem τ (E.part q) s B N v) (ht : s = t ∨ s = a)
    (he : s = f.id t a → ∃ r, b = Tree.ret r) :
    ∃ m, m < n ∧ Tw m (D, σ, q) (D ∪ N, v, q) := by
  cases hj with
  | before r =>
    rcases ht with he' | he'
    · obtain ⟨_, rfl⟩ := he he'
      subst s; rw [Tree.ret_bind, Tree.ret_bind] at h
      exact (h.wait hs).elim
    · subst s
      obtain ⟨rfl, h'⟩ := step_stop hW h hs
      rw [Finset.union_empty]
      exact ⟨1, by decide, .work (.after _) hb h'⟩
  | after r =>
    rcases ht with he' | he'
    · obtain ⟨_, rfl⟩ := he he'
      subst s; rw [Tree.ret_bind, Tree.ret_bind] at h
      obtain ⟨hh, rfl⟩ := h.give.2 _ _ _ hs
      rw [hh]
      exact ⟨0, by decide, .same _⟩
    · subst s; exact (h.missing hs.mem_pool).elim
  | child r =>
    rcases ht with he' | he'
    · subst s; exact (h.wait hs).elim
    · obtain ⟨_, rfl⟩ := he he'
      subst s; rw [Tree.ret_bind, Tree.ret_bind] at h
      obtain ⟨rfl, h'⟩ := step_stop hW h hs
      rw [Finset.union_empty]
      exact ⟨1, by decide, together_after h'⟩

include hW hI in
theorem step_down (hj : Job a n f k l) (hb : Scoped b) (h : Hm)
    (hs : Step M sem τ (E.part q) s B N v) (hd : Disjoint B D) :
    (∃ u', (U).step (D, σ, q) u' ∧ Tw n u' (D ∪ N, v, q)) ∨
      (∃ m, m < n ∧ Tw m (D, σ, q) (D ∪ N, v, q)) := by
  by_cases ht : s = t ∨ s = a
  · by_cases he : s = f.id t a → ∃ r, b = Tree.ret r
    · exact .inr (private_down hW hj hb h hs ht he)
    have ha : s = f.id t a := by by_contra hn; exact he (fun e => (hn e).elim)
    subst s
    have hn : b ≠ ⊥ := by
      intro he; rw [he, Tree.bot_bind, Tree.bot_bind] at h
      exact step_not_bot hs h.active
    obtain ⟨_, _, _, _, hb', hs', h'⟩ :=
      match_down hW hI h hb hn (fun r e => he (fun _ => ⟨r, e⟩)) hs hd
    exact .inl ⟨_, (by_of_step h.known h.left.fits hs' hd).step, .work hj hb' h'⟩
  · obtain ⟨_, hs', h'⟩ := h.other_down hW hI hs hd ⟨fun e => ht (.inr e), fun e => ht (.inl e)⟩
    exact .inl ⟨_, (by_of_step h.known h.left.fits hs' hd).step, .work hj hb h'⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem bind_bot_cases (h : Tree.bind b k = ⊥) : b = ⊥ ∨ ∃ r, b = Tree.ret r ∧ k r = ⊥ := by
  rcases Tree.cases b with hh | ⟨r, rfl⟩ | ⟨x, κ, rfl⟩
  · exact .inl hh
  · rw [Tree.ret_bind] at h; exact .inr ⟨r, rfl, h⟩
  · rw [Tree.bind_node] at h; exact (Tree.bot_ne_node _ _ h.symm).elim

include hW in
theorem bot_up (hj : Job a n f k l) (h : Hm) (hbot : σ.AtBot) :
    ∃ v, (U).SReach (D, τ, q) v ∧ (U).bot v := by
  obtain ⟨s, p₀, hs⟩ := hbot
  by_cases ht : s = t
  · subst s
    rcases bind_bot_cases (Prod.mk.inj (Option.some.inj (h.layout.1.symm.trans hs))).1 with
      rfl | ⟨r, he, _⟩
    · rw [Tree.bot_bind, Tree.bot_bind] at h
      exact ⟨_, .refl, _, _, h.active⟩
    · obtain ⟨_, hh, hv⟩ := finish_job hW hj h he
      exact ⟨_, hv.head hh, _, _, hs⟩
  · have ha := Finset.ne_of_mem_erase (Cfg.supports_thr h.small.pool hs).1
    exact ⟨_, .refl, _, _, (layout_else h.layout ⟨ha, ht⟩).1.trans hs⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem stop_ne_bot : (Tree.stopT : Thread) ≠ ⊥ := by
  rw [Tree.stopT_eq]; exact (Tree.bot_ne_node _ _).symm

theorem bot_down (hj : Job a n f k l) (h : Hm) (hbot : τ.AtBot) : σ.AtBot := by
  obtain ⟨s, p₀, hs⟩ := hbot
  by_cases ha : s = f.id t a
  · subst s
    rcases bind_bot_cases (Prod.mk.inj (Option.some.inj (h.active.symm.trans hs))).1 with
      rfl | ⟨r, _, he⟩
    · rw [Tree.bot_bind, Tree.bot_bind] at h
      exact ⟨_, _, h.layout.1⟩
    · cases hj with
      | before | after => exact (Tree.bot_ne_node _ _ he.symm).elim
      | child => exact (stop_ne_bot he).elim
  by_cases ht : s = t
  · subst s
    cases hj with
    | before | after => exact (ha rfl).elim
    | child => exact (Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (hs.symm.trans h.parent))).1).elim
  by_cases hh : s = a
  · subst s
    cases hj with
    | before => exact (stop_ne_bot (Prod.mk.inj (Option.some.inj (h.child.symm.trans hs))).1).elim
    | after => exact (h.missing (FMap.mem_dom_of_eq_some hs)).elim
    | child => exact (ha rfl).elim
  exact ⟨_, _, (layout_else h.layout ⟨hh, ht⟩).1.symm.trans hs⟩

include hW hI in
theorem together_up : (U).ISim U Tw := by
  constructor
  · intro n u v w hr hs
    cases hr with
    | same => exact .inl ⟨0, w, w, hs, .refl, .same w⟩
    | work hj hb h =>
      cases hs with
      | mk hf hs hd =>
        rw [Finset.union_right_comm, Finset.union_eq_left.mpr (h.known.supp_whole hf)]
        exact .inl (step_up hW hI hj hb h hs (hd.mono_right Finset.subset_union_left))
  · rintro n u v acc ⟨D', ξ, q'⟩ hr hm
    cases hr with
    | same => exact ⟨0, acc, _, hm, id, .same _⟩
    | work hj hb h =>
      obtain ⟨_, hm', h'⟩ := h.move_up hm
      exact ⟨_, acc, _, hm', id, .work hj hb h'⟩
  · intro n u v hr hh
    cases hr with
    | same => exact ⟨_, .refl, hh⟩
    | work hj _ h => exact bot_up hW hj h hh

include hW hI in
theorem together_down : (U).ISim U (fun n v u => Tw n u v) := by
  constructor
  · intro n v u w hr hs
    cases hr with
    | same => exact .inl ⟨0, w, w, hs, .refl, .same w⟩
    | work hj hb h =>
      cases hs with
      | mk hf hs hd =>
        rw [Finset.union_right_comm, Finset.union_eq_left.mpr (h.large.supp_whole hf)]
        rcases step_down hW hI hj hb h hs (hd.mono_right Finset.subset_union_left) with
          ⟨u', hs', h'⟩ | hh
        · exact .inl ⟨_, u', u', hs', .refl, h'⟩
        · exact .inr hh
  · rintro n v u acc ⟨D', ξ, q'⟩ hr hm
    cases hr with
    | same => exact ⟨0, acc, _, hm, id, .same _⟩
    | work hj hb h =>
      obtain ⟨_, hm', h'⟩ := h.move_down hm
      exact ⟨_, acc, _, hm', id, .work hj hb h'⟩
  · intro n v u hr hh
    cases hr with
    | same => exact ⟨_, .refl, hh⟩
    | work hj _ h => exact ⟨_, .refl, bot_down hj h hh⟩

theorem Together.equals {u v : State} (h : Tw n u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ ∨ v.2.1.pool.dom = ∅ → v.2.1 = u.2.1) := by
  cases h with
  | same => exact ⟨rfl, fun _ => rfl⟩
  | work _ _ h =>
    refine ⟨rfl, ?_⟩
    rintro (he | he)
    · exact (Finset.nonempty_iff_ne_empty.mp ⟨_, FMap.mem_dom_of_eq_some h.layout.1⟩ he).elim
    · exact (Finset.nonempty_iff_ne_empty.mp ⟨_, FMap.mem_dom_of_eq_some h.parent⟩ he).elim

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem Obs.of_le {o : Obs S E} (he : PoolLe M sem E D σ τ q) :
    o.seen U (D, σ, q) → o.seen U (D, τ, q) := by
  cases o with
  | ends => exact he.ends _ _
  | covers => exact he.covers _
  | divAt => exact he.divAt _
  | infs => exact he.infs

include hW hI in
theorem Together.observations {o : Obs S E} (h : Tw n (D, σ, q) (D, τ, q)) :
    o.seen U (D, σ, q) ↔ o.seen U (D, τ, q) := by
  refine ⟨Obs.of_le (PoolLe.of_isim (together_up hW hI) ?_ h),
    Obs.of_le (PoolLe.of_isim (together_down hW hI) ?_ h)⟩
  · exact fun _ _ _ hr => ⟨hr.equals.1, fun he => hr.equals.2 (.inl he)⟩
  · exact fun _ _ _ hr => ⟨hr.equals.1.symm, fun he => (hr.equals.2 (.inr he)).symm⟩

end SSA.Pool.ThreadLaws
