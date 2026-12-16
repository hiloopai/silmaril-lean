module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Private

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Pool
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable {σ τ : Config A} {a i j t : A} {k k' : Count A} {u v : ℕ}
  {g z : Resources A} {B N : Finset A}

variable {I : Finset A} {T T' : Tbl A (Heap A) (Std.Fml A)} {g' : Resources A}
  {m : Pool.Lbl A (Heap A) (Std.Fml A)}

private theorem no_cell {cl : LCell (Std.Fml A)} {p : Resources A}
    (hn : g.2.2.1.val a = none) (hj : Join p (cell (Heap A) a cl) g) : False := by
  obtain ⟨_, he, _⟩ := cell_sub ⟨p, hj⟩
  rw [hn] at he
  cases he

theorem lock_ne (act : EAct sem T g m T' g') (hn : g.2.2.1.val a = none) (hl : T.lk.val a ≠ none) :
    m.lockOf ≠ some a := by
  intro eq
  cases act with
  | fork | stop | gone => cases eq
  | node _ h =>
    cases h with
    | fork | join | detach | stop => cases eq
    | newlock _ _ _ _ he _ _ _ => cases Option.some.inj eq; exact hl he
    | acquire _ _ _ _ hj _ _ _ | release _ _ _ _ hj _ _ _ _ | destroy _ _ _ hj _ _ =>
      cases Option.some.inj eq
      exact no_cell hn hj

theorem lock_same (act : EAct sem T g m T' g') (hn : m.lockOf ≠ some a) :
    T'.lk.val a = T.lk.val a := by
  cases act with
  | fork _ _ h _ | stop _ _ _ _ _ h => exact (h.lkSet hn none).2
  | gone => rfl
  | node _ h => exact (h.lkSet hn none).2

private theorem no_handle {p r : Resources A} {c : Code A}
    (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) (hj : Join r (handle l a i) p) :
    g.2.1.val i = none := by
  obtain ⟨_, _, _, h₁, _, h₂⟩ := hf.prod.take2 Cfg.env_mem_slots
    (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)) (by intro e; cases e)
  rw [Cfg.part_thr_of ht] at h₁
  obtain ⟨_, h, _⟩ := join_assoc' h₂ h₁
  exact no_hdl_of_join h hj

theorem worker_ne (act : EAct sem σ.toTbl g m T' g') (hn : g.2.2.1.val a = none)
    (hn' : g.2.1.val i = none) (w : Worker σ l a i k u) : m.thrOf ≠ some i := by
  have table : ∃ e, σ.th.val i = some (half a (occupied l), e) := by
    rcases w.table with h | h <;> exact ⟨_, h.1⟩
  obtain ⟨e, he⟩ := table
  intro eq
  cases act with
  | fork _ _ h _ =>
    cases Option.some.inj eq
    cases h with
    | fork _ _ h _ => cases h.symm.trans he
  | stop _ _ _ hr hv h =>
    cases Option.some.inj eq
    cases h with
    | stop _ _ _ ht hm hj =>
      have ee := (Prod.mk.inj (Option.some.inj (ht.symm.trans he))).1
      rw [ee] at hm
      change _ = share a (occupied l) at hm
      rw [hm] at hj
      obtain ⟨_, _, hz⟩ := join_assoc hj hr
      exact no_cell hn (join_comm hz)
  | gone _ _ _ _ hv _ => cases Option.some.inj eq; cases hv.symm.trans he
  | node hp h =>
    cases h with
    | newlock | acquire | release | destroy => cases eq
    | fork | stop => exact hp
    | join _ _ _ hj _ _ | detach _ _ _ hj _ _ _ =>
      cases Option.some.inj eq
      have hh := hdl_sub ⟨_, hj⟩
      cases hn'.symm.trans hh

theorem Phase.thread_ne (h : Phase σ l a t k I) (hf : FitsAt sem σ g z)
    (hm : EAct sem σ.toTbl g m T' g') (hi : i ∈ I) : m.thrOf ≠ some i := by
  have hn := h.no_share hf
  cases h with
  | first | finish => simp at hi
  | second _ ht hj w | last _ ht hj w _ =>
    obtain rfl := Finset.mem_singleton.mp hi
    exact worker_ne hm hn (no_handle hf ht hj) w
  | both _ _ _ ht hj w v _ =>
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact worker_ne hm hn (no_handle hf ht (join_comm hj)) w
    · obtain rfl := Finset.mem_singleton.mp hi
      exact worker_ne hm hn (no_handle hf ht hj) v

theorem Phase.move (h : Phase σ l a t k I) (he : τ.pool = σ.pool)
    (hv : ∀ j ∈ I, View σ τ j) : Phase τ l a t k I := by
  cases h with
  | first eq ht => exact .first eq (he.symm ▸ ht)
  | finish eq ht => exact .finish eq (he.symm ▸ ht)
  | second hn ht hj w =>
    exact .second hn (he.symm ▸ ht) hj (w.transport (hv _ (Finset.mem_singleton_self _)) fun _ => rfl)
  | last hn ht hj w eq =>
    exact .last hn (he.symm ▸ ht) hj (w.transport (hv _ (Finset.mem_singleton_self _)) fun _ => rfl) eq
  | both hn hm ne ht hj w v eq =>
    exact .both hn hm ne (he.symm ▸ ht) hj (w.transport (hv _ (Finset.mem_insert_self ..)) fun _ => rfl)
      (v.transport (hv _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) fun _ => rfl) eq

theorem Active.move (h : Active σ l t) (hf : FitsAt sem σ g z) (he : ∀ i, σ.out.val i = none)
    {lab} (mv : Move sem σ g lab τ g') : Active τ l t := by
  cases mv with
  | quiet => exact h
  | cont hout _ _ => rw [he] at hout; cases hout
  | node hm _ =>
    obtain ⟨a, k, I, hl, hp, hc⟩ := h
    have eq := lock_same hm (lock_ne hm (hp.no_share hf) (by rw [hl]; exact Option.some_ne_none _))
    exact ⟨a, k, I, eq.trans hl,
      hp.move rfl (fun i hi => ⟨rfl, rfl, (hm.thSet (hp.thread_ne hf hm hi) none).2⟩), hc⟩

end SSA.Refinement.NaturalOrder.N8.Proofs
