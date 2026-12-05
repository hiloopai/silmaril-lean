module

public import Silmaril.Cerberus.Bmc.CoreDirectFork.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreDirectFork.Correctness
import Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms
import Silmaril.Cerberus.Bmc.CoreOccurrenceIds.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreDirectFork

open Core CoreAdapter CorePreexec
open Preexec hiding Raw

variable {σ a : Type} {M : MemoryModel}

/-- Numbering is injective across both the arm namespaces and their local paths. -/
theorem forkId_injective (s t : Slot) (p q : Path) (id : ActionId)
    (hs : forkId s p = some id) (ht : forkId t q = some id) : s = t ∧ p = q :=
  Proofs.Cerberus.Bmc.CoreDirectFork.forkId_injective s t p q id hs ht

theorem prefixId_eq : forkId 0 [] = some prefixId := rfl

/-- Every leaf enumerated by the admitted arm traversal has an ID. -/
theorem occurrence_has_id (slot : Slot) (e : E M a) (o : Path × Act M a)
    (h : o ∈ CoreActionMetadata.occurrences [] e) : ∃ id, forkId slot o.1 = some id := by
  obtain ⟨n, hn⟩ := CoreOccurrenceIds.occurrence_has_id e o h
  exact ⟨4 * n + slot.val, by simp [forkId, hn]⟩

/-- Exact fresh-child traversal, with the same saved parent for each direct arm. -/
theorem schedules_iff (parent next : ThreadId) (bs : List (Body σ)) (l : Layout) :
    Schedules parent next bs l ↔ schedule parent next bs = l :=
  Proofs.Cerberus.Bmc.CoreDirectFork.schedules_iff parent next bs l

theorem schedule_supply (parent next : ThreadId) (bs : List (Body σ)) :
    (schedule parent next bs).next = next + slotsUsed bs :=
  Proofs.Cerberus.Bmc.CoreDirectFork.schedule_supply parent next bs

/-- Each fresh child key is installed once, including nested children. -/
theorem schedule_keys (parent next : ThreadId) (bs : List (Body σ)) :
    (schedule parent next bs).parents.map Prod.fst = List.range' next (slotsUsed bs) :=
  Proofs.Cerberus.Bmc.CoreDirectFork.schedule_keys parent next bs

/-- Tags enumerate exactly the emitted carrier, which has no initial actions. -/
theorem carrier_layout (r : Raw σ) :
    r.sourceInput.build.initialActions = [] ∧
    r.layout.tags.map Prod.fst = ids r.sourceInput.build ∧
    (r.layout.parents.map Prod.fst).Nodup :=
  Proofs.Cerberus.Bmc.CoreDirectFork.carrier_layout r

/-- The raw order list contains just the allowed prefix product and each arm's
own source order; parallel composition itself adds no pairs. -/
theorem order_iff (r : Raw σ) (i j : ActionId) : (i,j) ∈ r.order ↔
    (i = r.leader.id ∧ (r.mode = .strong ∨ r.leader.polarity = .pos) ∧
      ∃ b ∈ r.arms, b.Present j) ∨ ∃ b ∈ r.arms, b.Before i j :=
  Proofs.Cerberus.Bmc.CoreDirectFork.order_iff r i j

/-- Ordinary `po` is same-thread. `asw` checks a direct parent edge in either
thread direction, but preserves the orientation of the order candidate. -/
theorem po_asw (r : Raw σ) (i j : ActionId) :
    let s := r.sourceInput
    ((i,j) ∈ s.build.po ↔ (i,j) ∈ r.order ∧ s.threadOf i = s.threadOf j) ∧
    ((i,j) ∈ s.build.asw ↔ (i,j) ∈ r.order ∧
      (s.parent (s.threadOf i) = some (s.threadOf j) ∨ s.parent (s.threadOf j) = some (s.threadOf i))) :=
  Proofs.Cerberus.Bmc.CoreDirectFork.po_asw r i j

/-- The complete checked shape and child adapter receipts use the input tree. -/
theorem generate_sound (ρ : CoreGuard.Bindings Sym σ) (e : E M a) (g : Generated σ)
    (h : generate ρ e = some g) : Matches ρ e g.val :=
  Proofs.Cerberus.Bmc.CoreDirectFork.generate_sound ρ e g h

/-- No child rows are dropped or invented, including in inactive branches. -/
theorem ArmMatches.table {ρ : CoreGuard.Bindings Sym σ} {slot : Slot} {e : E M a} {arm : Arm σ}
    (h : ArmMatches ρ slot e arm) :
    List.Forall₂ (CoreActionMetadata.RowMatches (forkId slot)) (CoreActionMetadata.occurrences [] e) arm.rows :=
  CoreActionMetadata.collect_exact _ _ _ h.rows

end Silmaril.Cerberus.Bmc.CoreDirectFork
