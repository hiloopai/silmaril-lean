module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Parent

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

variable {σ τ : Config A} {a i j t : A} {k k' : Count A} {u v fuel : ℕ}
  {g z : Resources A} {B N : Finset A}

variable {p q r : Resources A} {I : Finset A}

private def amount (a : A) (p : Resources A) :=
  (p.2.2.1.val a).elim (0 : ℚ) LCell.q

omit [DecidableEq A] [Infinite A] in
private theorem bounds (a : A) (p : Resources A) : 0 ≤ amount a p ∧ amount a p ≤ 1 := by
  unfold amount
  cases p.2.2.1.val a with
  | none => exact ⟨le_refl _, zero_le_one⟩
  | some c => exact ⟨c.pos.le, c.le⟩

omit [DecidableEq A] [Infinite A] in
private theorem absent (h : amount a p ≤ 0) : p.2.2.1.val a = none := by
  cases he : p.2.2.1.val a with
  | none => rfl
  | some c =>
    unfold amount at h
    rw [he] at h
    exact (not_le_of_gt c.pos h).elim

private theorem add (a : A) (h : Join p q r) : amount a r = amount a p + amount a q := by
  unfold amount
  have e := h.2.2.1 a
  cases hp : p.2.2.1.val a with
  | none => rw [hp] at e; simp [OJoin.none_left_iff.mp e]
  | some c =>
    cases hq : q.2.2.1.val a with
    | none => rw [hp, hq] at e; simp [OJoin.none_right_iff.mp e]
    | some d =>
      obtain ⟨b, hb, he⟩ := FMap.join_val_some h.2.2.1 hp hq
      rw [he]
      exact hb.2.2.1

omit [Infinite A] in
private theorem at_share : amount a (share a (occupied l)) = 1/2 := by
  simp only [amount, share, cell, FMap.val_single_self]
  rfl

omit [Infinite A] in
private theorem at_owned (n : ℕ) : amount a (owned l a n) = 1/2 := by
  simp only [amount, heldShare, cell, FMap.val_single_self]
  rfl

private theorem at_parent {c : Code A} (ht : σ.pool.val t = some (c, p))
    (hj : Join (share a (occupied l)) (handle l a i) p) :
    amount a (σ.part g (.thr t)) = 1/2 := by
  rw [Cfg.part_thr_of ht, add a hj, at_share]
  change 1/2 + 0 = (1/2 : ℚ)
  exact add_zero _

/-- Whether live or stopped, the worker owns a half share in a
non-environment slot indexed by its id. -/
private theorem worker_slot (w : Worker σ l a i k u fuel) :
    ∃ s ∈ σ.slots, (s = .thr i ∨ s = .ent i) ∧ amount a (σ.part g s) = 1/2 := by
  cases w with
  | waiting _ ht | stopping _ ht =>
    refine ⟨.thr i, Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht), .inl rfl, ?_⟩
    rw [Cfg.part_thr_of ht]
    exact at_share
  | reading _ _ ht | writing _ _ ht | leaving _ _ ht =>
    refine ⟨.thr i, Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht), .inl rfl, ?_⟩
    rw [Cfg.part_thr_of ht]
    exact at_owned _
  | stopped ht _ _ =>
    refine ⟨.ent i, Cfg.ent_mem_slots.mpr (FMap.mem_dom_of_eq_some ht), .inr rfl, ?_⟩
    rw [Cfg.part_ent_of ht]
    exact at_share

private theorem two_slots (hz : FitsAt sem σ g z) {s s' : Slot A}
    (h : s ∈ σ.slots) (h' : s' ∈ σ.slots) (ne : s ≠ s') (he : s ≠ .env) (he' : s' ≠ .env)
    (h₁ : amount a (σ.part g s) = 1/2) (h₂ : amount a (σ.part g s') = 1/2) :
    g.2.2.1.val a = none := by
  obtain ⟨x, prod, henv⟩ := hz.prod.take Cfg.env_mem_slots
  obtain ⟨y, _, _, hj, _, hj'⟩ := prod.take2 (Finset.mem_erase.mpr ⟨he, h⟩)
    (Finset.mem_erase.mpr ⟨he', h'⟩) ne
  have tot := (bounds a z).2
  rw [add a henv, add a hj', add a hj, h₁, h₂] at tot
  change amount a g + (1/2 + (1/2 + amount a y)) ≤ 1 at tot
  exact absent (by linarith only [tot, (bounds a y).1])

theorem Phase.no_share (h : Phase σ l a t k I fuel) (hz : FitsAt sem σ g z) :
    g.2.2.1.val a = none := by
  have ht := Cfg.thr_mem_slots.mpr h.live
  cases h with
  | first _ hp | finish _ hp =>
    obtain ⟨y, _, _, hj, _, hj'⟩ := hz.prod.take2 Cfg.env_mem_slots ht (by intro e; cases e)
    have tot := (bounds a z).2
    rw [add a hj', add a hj, Cfg.part_thr_of hp] at tot
    have hf : amount a (full a (occupied l)) = 1 := by simp [amount, full, cell]
    rw [hf] at tot
    change amount a g + (1 + amount a y) ≤ 1 at tot
    exact absent (by linarith only [tot, (bounds a y).1])
  | second hn hp hj w | last hn hp hj w _ =>
    obtain ⟨s, hs, eq, ham⟩ := worker_slot (g := g) w
    refine two_slots hz hs ht ?_ ?_ (by intro e; cases e) ham (at_parent hp hj)
    · rcases eq with rfl | rfl <;> simp [hn]
    · rcases eq with rfl | rfl <;> simp
  | both _ _ ne _ _ w w' _ =>
    obtain ⟨s, hs, eq, ham⟩ := worker_slot (g := g) w
    obtain ⟨s', hs', eq', ham'⟩ := worker_slot (g := g) w'
    refine two_slots hz hs hs' ?_ ?_ ?_ ham ham'
    · rcases eq with rfl | rfl <;> rcases eq' with rfl | rfl <;> simp [ne]
    · rcases eq with rfl | rfl <;> simp
    · rcases eq' with rfl | rfl <;> simp

end SSA.Refinement.NaturalOrder.N8.Proofs
