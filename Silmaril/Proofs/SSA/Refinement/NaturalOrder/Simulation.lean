module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Replay

/-! Neel Krishnaswami, *ssa-v2*, concurrent invariant safety §1.3, N8.
Compare two pools with a common exterior and return using an indexed
simulation and the named-start renaming principle. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Pool
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

variable {σ τ : Config A} {a i j t : A} {k k' : Count A} {u v : ℕ}
  {g z : Resources A} {B N : Finset A}

variable {n : ℕ} {T : Table A} {o : Option (Std.Fml A)} {p : Resources A}
  {E : Pool.Env A (Heap A) (Std.Fml A) (Val A)} {q : E.Q} {D' : Finset A}

private theorem worker_ne_bot (h : Worker σ l a i k u n) : σ.pool.val i ≠ some (⊥, p) := by
  intro he
  cases h with
  | stopped _ ht _ => cases ht.symm.trans he
  | waiting _ ht | stopping _ ht | reading _ _ ht | writing _ _ ht | leaving _ _ ht =>
    exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (he.symm.trans ht))).1

private theorem phase_ne_bot {I : Finset A} (h : Phase σ l a t k I n) (hc : Covers σ t I) :
    ¬ σ.AtBot := by
  rintro ⟨s, p, he⟩
  by_cases eq : s = t
  · subst s
    cases h with
    | first _ ht | second _ ht _ _ | both _ _ _ ht _ _ _ _ | last _ ht _ _ _ | finish _ ht =>
      exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (he.symm.trans ht))).1
  · have hi : s ∈ I := by
      by_contra hn
      cases (hc s eq hn).symm.trans he
    cases h with
    | first | finish => simp at hi
    | second _ _ _ w | last _ _ _ w _ =>
      obtain rfl := Finset.mem_singleton.mp hi
      exact worker_ne_bot w he
    | both _ _ _ _ _ w w' _ =>
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact worker_ne_bot w he
      · obtain rfl := Finset.mem_singleton.mp hi
        exact worker_ne_bot w' he

private theorem stage_ne_bot (h : Stage T l t o σ n) (hn : n ≠ 0) : ¬ σ.AtBot := by
  cases h with
  | active _ ph hc _ => exact phase_ne_bot ph hc
  | start | read | write => exact one_not_atBot
  | done => exact (hn rfl).elim

private abbrev State (E : Pool.Env A (Heap A) (Std.Fml A) (Val A)) := Finset A × Config A × E.Q

/-- Match a private computation against the return it can reach.
After that point the two pools coincide, but the first can know more names. -/
private inductive Ahead (E : Pool.Env A (Heap A) (Std.Fml A) (Val A)) : ℕ → State E → State E → Prop
  | privateWork {D D' : Finset A} {σ : Config A} {q : E.Q} {T : Table A} {l t : A} {o : Option (Std.Fml A)} {n : ℕ} :
      D' ⊆ D → Stage T l t o σ n → n ≠ 0 →
      Ahead E n (D, σ, q) (D', readyPool T l t o, q)
  | same {D D' : Finset A} {σ : Config A} {q : E.Q} : D' ⊆ D → Ahead E 0 (D, σ, q) (D', σ, q)

private theorem ahead (h : Stage T l t o σ n) (hd : D' ⊆ D) :
    Ahead E n (D, σ, q) (D', readyPool T l t o, q) := by
  by_cases hn : n = 0
  · subst n; rw [h.zero]; exact .same hd
  · exact .privateWork hd h hn

private theorem aligned {x y : State E} (h : Ahead E n x y) :
    y.2.2 = x.2.2 ∧ (x.2.1.pool.dom = ∅ → y.2.1 = x.2.1) := by
  cases h with
  | same => exact ⟨rfl, fun _ => rfl⟩
  | privateWork _ stage _ =>
    exact ⟨rfl, fun he => (Finset.nonempty_iff_ne_empty.mp ⟨_, stage.live⟩ he).elim⟩

private theorem ahead_sim : (sys M sem E).ISim (sys M sem E) (Ahead E) where
  step := by
    intro n x y x' h hs
    cases h with
    | same hd =>
      cases hs with
      | mk fit st dis =>
        exact .inl ⟨0, _, _, .mk fit st (dis.mono_right (Finset.union_subset_union_left hd)),
          .refl, .same (Finset.union_subset_union_left (Finset.union_subset_union_left hd))⟩
    | privateWork hd stage hn =>
      cases hs with
      | mk fit st dis =>
        obtain ⟨m, dec, stage'⟩ := stage.step hn st
        exact .inr ⟨m, by omega,
          ahead stage' ((hd.trans Finset.subset_union_left).trans Finset.subset_union_left)⟩
  move := by
    intro n x y b x' h hm
    cases h with
    | same hd =>
      cases hm with
      | mk fit act mv fit' dis =>
        exact ⟨0, b, _, .mk fit act mv fit' (dis.mono_right (Finset.union_subset_union_left hd)),
          id, .same (Finset.union_subset_union_left (Finset.union_subset_union_left hd))⟩
    | @privateWork D D' σ q T l t o n hd stage hn =>
      cases hm with
      | mk fit act mv fit' dis =>
        obtain ⟨T', stage', mv'⟩ := stage.move fit mv
        obtain ⟨_, _, _, _, f, eq⟩ := stage.schedule fit D
        obtain ⟨_, _, _, _, f', _⟩ := stage'.schedule fit'.choose_spec D
        rw [← eq] at dis
        refine ⟨n, b, _, .mk f act mv' ⟨_, f'⟩ (dis.mono_right (Finset.union_subset_union_left hd)),
          id, .privateWork ?_ stage' hn⟩
        rw [eq]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left hd)
  bot := by
    intro n x y h hb
    cases h with
    | same => exact ⟨_, .refl, hb⟩
    | privateWork _ stage hn => exact (stage_ne_bot stage hn hb).elim

/-- The scheduler can finish the target before replay begins. Its fresh
names are handled by Krishnaswami's renaming theorem for named starts. -/
theorem compare [MulAction (FinPerm A) E.Q] {m : ℕ}
    (h : Stage T l t o σ n) (h' : Stage T l t o τ m)
    (hs : Known E D σ q) (ht : Known E D τ q) (hf : Fits sem τ (E.part q)) :
    PoolLe M sem E D σ τ q := by
  obtain ⟨K, _, hd, hr, _⟩ := h'.schedule hf.choose_spec D
  exact PoolLe.of_sreach_le Heap.w1 Std.mt_equivariantD16 (Std.thr A).sem_smul hs ht hd hr
    (PoolLe.of_isim ahead_sim (fun _ _ _ hR => aligned hR) (ahead h (Finset.Subset.refl K)))

theorem empty_no_div (h : σ.pool.dom = ∅) : ¬ (sys M sem E).Div (D, σ, q) := by
  intro dv
  rcases dv.unfold with ⟨i, _, hi⟩ | ⟨_, step, _⟩
  · exact Finset.notMem_empty i (h ▸ FMap.mem_dom_of_eq_some hi)
  · cases step with
    | mk _ st _ => exact Finset.notMem_empty _ (h ▸ st.mem_pool)

theorem Stage.no_div (stage : Stage T l t o σ n) : ¬ (sys M sem E).Div (D, σ, q) := by
  intro dv
  have bad := ahead_sim.div (ahead stage (Finset.Subset.refl D)) dv
  rcases bad.unfold with ⟨i, _, hi⟩ | ⟨_, step, dv'⟩
  · obtain rfl : i = t := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some hi)
    exact Tree.bot_ne_ret _ (Prod.mk.inj (Option.some.inj (hi.symm.trans (FMap.val_single_self ..)))).1
  · cases step with
    | @mk _ _ _ _ i _ _ _ _ st _ =>
      obtain rfl : i = t := Finset.mem_singleton.mp st.mem_pool
      obtain ⟨_, _, rfl⟩ := st.ret_inv (FMap.val_single_self ..)
      unfold readyPool at dv'
      rw [Cfg.one_dropThr_putOut] at dv'
      exact empty_no_div rfl dv'

end SSA.Refinement.NaturalOrder.N8.Proofs
