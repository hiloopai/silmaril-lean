module

public import Silmaril.Cerberus.Bmc.CoreDirectFork.Defs
public import Silmaril.Cerberus.Bmc.CoreOccurrenceIds.Thms
public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms
public import Silmaril.Cerberus.Bmc.CorePreexec.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreDirectFork

open Silmaril.Cerberus hiding ThreadId
open Core Bmc.CorePreexec
open Bmc.Preexec hiding Raw
open Silmaril.Cerberus.Bmc.CoreDirectFork hiding lower generate

variable {σ a : Type} {M : MemoryModel}

theorem forkId_injective (s t : Slot) (p q : Bmc.CoreAdapter.Path) (id : ActionId)
    (hs : forkId s p = some id) (ht : forkId t q = some id) : s = t ∧ p = q := by
  obtain ⟨u, hu, eu⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨v, hv, ev⟩ := Option.map_eq_some_iff.mp ht
  have hst : 4 * u + s.val = 4 * v + t.val := eu.trans ev.symm
  have hsl := s.isLt
  have htl := t.isLt
  have arith (u v x y : Nat) (hx : x < 4) (hy : y < 4) (h : 4 * u + x = 4 * v + y) :
      u = v ∧ x = y := by omega
  have hdigits := arith u v s.val t.val hsl htl hst
  exact ⟨Fin.ext hdigits.2, Bmc.CoreOccurrenceIds.idOf_injective p q u hu (hdigits.1.symm ▸ hv)⟩

theorem schedules_iff (parent next : ThreadId) (bs : List (Body σ)) (l : Layout) :
    Schedules parent next bs l ↔ schedule parent next bs = l := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons hx _ ih => simp [schedule, hx, ih]
  · rintro rfl
    induction bs generalizing next with
    | nil => exact .nil _
    | cons b bs ih => exact .cons rfl (ih _)

theorem schedule_supply (parent next : ThreadId) (bs : List (Body σ)) :
    (schedule parent next bs).next = next + slotsUsed bs := by
  induction bs generalizing next with
  | nil => simp [schedule, slotsUsed]
  | cons b bs ih =>
    simp only [schedule, ih, layout_next, slotsUsed, List.map_cons, List.sum_cons]
    simp only [Nat.add_assoc]

theorem schedule_keys (parent next : ThreadId) (bs : List (Body σ)) :
    (schedule parent next bs).parents.map Prod.fst = List.range' next (slotsUsed bs) := by
  induction bs generalizing next with
  | nil => simp [schedule, slotsUsed]
  | cons b bs ih =>
    simp only [schedule, List.map_cons, List.map_append, ih, layout_next, layout_parent_keys,
      slotsUsed, List.sum_cons]
    rw [← List.range'_append_1]
    simp only [Nat.add_assoc, Nat.add_comm 1 b.freshCount, List.range'_succ, List.cons_append]

theorem schedule_tags (parent next : ThreadId) (bs : List (Body σ)) :
    (schedule parent next bs).tags.map Prod.fst = (bs.flatMap Body.lowerActions).map Action.id := by
  induction bs generalizing next with
  | nil => rfl
  | cons b bs ih => simp [schedule, ih, layout_ids]

theorem order_iff (r : Raw σ) (i j : ActionId) : (i,j) ∈ r.order ↔
    (i = r.leader.id ∧ (r.mode = .strong ∨ r.leader.polarity = .pos) ∧
      ∃ b ∈ r.arms, b.Present j) ∨ ∃ b ∈ r.arms, b.Before i j := by
  have hOrder : (i,j) ∈ (r.arms.map Body.orderPlan).flatMap OrderPlan.order ↔
      ∃ b ∈ r.arms, b.Before i j := by
    simp [List.mem_flatMap, List.mem_map, mem_order]
  by_cases h : r.mode = .strong ∨ r.leader.polarity = .pos
  · have h' : (r.mode == .strong || r.leader.polarity == .pos) = true := by simpa using h
    simp [Raw.order, h, h', cross, hOrder, List.mem_map, mem_ids, and_comm, eq_comm (a := r.leader.id)]
  · have h' : (r.mode == .strong || r.leader.polarity == .pos) = false := by simpa using h
    simp [Raw.order, h, h', cross, hOrder]

theorem po_asw (r : Raw σ) (i j : ActionId) :
    let s := r.sourceInput
    ((i,j) ∈ s.build.po ↔ (i,j) ∈ r.order ∧ s.threadOf i = s.threadOf j) ∧
    ((i,j) ∈ s.build.asw ↔ (i,j) ∈ r.order ∧
      (s.parent (s.threadOf i) = some (s.threadOf j) ∨ s.parent (s.threadOf j) = some (s.threadOf i))) := by
  simp [SourceInput.build, Raw.sourceInput]

theorem generate_sound (ρ : Bmc.CoreGuard.Bindings Sym σ) (e : E M a) (g : Generated σ)
    (h : Bmc.CoreDirectFork.generate ρ e = some g) : Matches ρ e g.val := by
  unfold Silmaril.Cerberus.Bmc.CoreDirectFork.generate at h
  obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · split at h
    · cases Option.some.inj h
      exact r.property
    · contradiction
  · contradiction

theorem carrier_layout (r : Raw σ) :
    r.sourceInput.build.initialActions = [] ∧
    r.layout.tags.map Prod.fst = ids r.sourceInput.build ∧
    (r.layout.parents.map Prod.fst).Nodup := by
  refine ⟨by simp [Raw.sourceInput, SourceInput.build], ?_, ?_⟩
  · simp [Raw.layout, Raw.sourceInput, Raw.prefixAction, SourceInput.build, ids, allActions, schedule_tags]
  · change ((schedule 0 1 r.arms).parents.map Prod.fst).Nodup
    rw [schedule_keys]
    exact List.nodup_range'

end Silmaril.Proofs.Cerberus.Bmc.CoreDirectFork
