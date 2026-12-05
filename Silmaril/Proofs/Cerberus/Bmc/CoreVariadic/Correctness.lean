module

public import Silmaril.Cerberus.Bmc.CoreVariadic.Defs
public import Silmaril.Cerberus.Bmc.CoreOccurrenceIds.Thms
public import Silmaril.Cerberus.Bmc.CorePreexec.Thms
public import Silmaril.Cerberus.Bmc.CoreDirectFork.Thms
public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreVariadic

open Silmaril.Cerberus hiding ThreadId
open Core Bmc.CoreAdapter Bmc.CorePreexec Bmc.Preexec
open Silmaril.Cerberus.Bmc.CoreVariadic hiding generate

variable {σ a : Type} {M : MemoryModel}

private theorem pathBits_binary (p : Path) : ∀ b ∈ pathBits p, b < 2 := by
  induction p with
  | nil => simp [pathBits]
  | cons i p ih =>
    intro b hb
    simp only [pathBits, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · have := List.eq_of_mem_replicate hb
      omega
    · decide
    · exact ih b hb

theorem pathId_encoding (p : Path) : Bmc.CoreOccurrenceIds.idOf (pathBits p) = some (pathId p) := by
  obtain ⟨id, hid⟩ := (Bmc.CoreOccurrenceIds.idOf_exists _).2 (pathBits_binary p)
  simp [pathId, hid]

private theorem splitCode (i j : Nat) (p q : Path)
    (h : List.replicate i 1 ++ 0 :: p = List.replicate j 1 ++ 0 :: q) : i = j ∧ p = q := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ] at h
    | succ j =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih j h
      exact ⟨rfl, rfl⟩

private theorem pathBits_inj (p q : Path) (h : pathBits p = pathBits q) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons j q => cases j <;> simp [pathBits, List.replicate_succ] at h
  | cons i p ih =>
    cases q with
    | nil => cases i <;> simp [pathBits, List.replicate_succ] at h
    | cons j q =>
      obtain ⟨rfl, htail⟩ := splitCode i j _ _ h
      exact congrArg (i :: ·) (ih q htail)

theorem pathId_injective (p q : Path) (h : pathId p = pathId q) : p = q :=
  pathBits_inj p q (Bmc.CoreOccurrenceIds.idOf_injective _ _ _ (pathId_encoding p) (h ▸ pathId_encoding q))

private theorem sig_guard (g : Guard σ) (as : List (Bmc.Preexec.Action σ)) :
    (as.map (guardAction g)).map signature = as.map signature := by
  simp [List.map_map, Function.comp_def, guardAction, signature]

private theorem sameThread_exact {l r : Plan σ} (hl : l.Lawful) (hr : r.Lawful) (t n : ThreadId) :
    let x := l.sameThread r t n
    x.tags.map Prod.fst = l.actions.map Bmc.Preexec.Action.id ++ r.actions.map Bmc.Preexec.Action.id ∧
    x.next = n + (l.slots + r.slots) ∧
    x.parents.map Prod.fst = List.range' n (l.slots + r.slots) := by
  simp [Plan.sameThread, Layout.join, hl.tagIds, hr.tagIds, hl.next, hr.next, hl.keys, hr.keys,
    List.range'_append_1, Nat.add_assoc]

theorem lawful_empty : (Plan.empty (σ := σ)).Lawful :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem lawful_action (x : Bmc.Preexec.Action σ) : (Plan.action x).Lawful :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem lawful_branch (g h : Guard σ) {l r : Plan σ} (hl : l.Lawful) (hr : r.Lawful) :
    (Plan.branch g h l r).Lawful := by
  refine ⟨by simp [Plan.branch, OrderPlan.join, hl.orderIds, hr.orderIds, Function.comp_def, guardAction], ?_, ?_, ?_⟩
  · intro t n
    simpa [Plan.branch, Function.comp_def, guardAction] using (sameThread_exact hl hr t n).1
  · exact fun t n => (sameThread_exact hl hr t n).2.1
  · exact fun t n => (sameThread_exact hl hr t n).2.2

theorem lawful_seq (mode : SeqMode) (drop : Option (Guard σ)) {l r : Plan σ} (hl : l.Lawful) (hr : r.Lawful) :
    (Plan.seq mode drop l r).Lawful := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases drop <;> simp [Plan.seq, hl.orderIds, hr.orderIds, Function.comp_def, guardAction]
  · intro t n
    cases drop <;> simpa [Plan.seq, Function.comp_def, guardAction] using (sameThread_exact hl hr t n).1
  · exact fun t n => (sameThread_exact hl hr t n).2.1
  · exact fun t n => (sameThread_exact hl hr t n).2.2

theorem schedules_iff (parent n : ThreadId) (ps : List (Plan σ)) (l : Layout) :
    Schedules parent n ps l ↔ schedule parent n ps = l := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons hx _ ih => simp [schedule, hx, ih]
  · rintro rfl
    induction ps generalizing n with
    | nil => exact .nil _
    | cons p ps ih => exact .cons rfl (ih _)

theorem schedule_exact (ps : List (Plan σ)) (h : ∀ p ∈ ps, Plan.Lawful p) (t n : ThreadId) :
    let l := schedule t n ps
    l.tags.map Prod.fst = (ps.flatMap Plan.actions).map Bmc.Preexec.Action.id ∧
    l.next = n + forkSlots ps ∧ l.parents.map Prod.fst = List.range' n (forkSlots ps) := by
  induction ps generalizing n with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p ps ih =>
    have hp := h p (List.mem_cons_self ..)
    obtain ⟨ht, hn, hk⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (p.layout n (n+1)).next
    refine ⟨by simp [schedule, hp.tagIds, ht], ?_, ?_⟩
    · change (schedule t (p.layout n (n+1)).next ps).next = _
      rw [hn, hp.next]
      simp only [forkSlots, List.map_cons, List.sum_cons, Nat.add_assoc]
    · change n :: ((p.layout n (n+1)).parents ++ (schedule t (p.layout n (n+1)).next ps).parents).map Prod.fst = _
      rw [List.map_append, hp.keys, hk, hp.next]
      simp only [forkSlots, List.map_cons, List.sum_cons]
      rw [← List.range'_append_1]
      simp only [Nat.add_assoc, Nat.add_comm 1 p.slots, List.range'_succ, List.cons_append]

theorem lawful_par (ps : List (Plan σ)) (h : ∀ p ∈ ps, Plan.Lawful p) : (Plan.par ps).Lawful := by
  refine ⟨?_, fun t n => (schedule_exact ps h t n).1, fun t n => (schedule_exact ps h t n).2.1,
    fun t n => (schedule_exact ps h t n).2.2⟩
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (List.mem_cons_self ..)
    have hr := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simpa [Plan.par, hp.orderIds] using congrArg ((p.actions.map Bmc.Preexec.Action.id) ++ ·) hr

private theorem seq_align (mode : SeqMode) {l r : Result σ}
    (hl : signatures l.rows = l.plan.actions.map signature) (hr : signatures r.rows = r.plan.actions.map signature) :
    signatures (l.seq mode r).rows = (l.seq mode r).plan.actions.map signature := by
  simp [Result.seq, Plan.seq, signatures, ← hl, ← hr]

private theorem append_matches {s t : List (Occurrence M a)} {u v : List Row}
    (h : List.Forall₂ RowMatches s u) (h' : List.Forall₂ RowMatches t v) :
    List.Forall₂ RowMatches (s ++ t) (u ++ v) := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

private theorem classifies_id {id : ActionId} {act : PolarizedAction M a BaseType Sym}
    {entry : Bmc.CoreActionMetadata.Entry} (h : Bmc.CoreActionMetadata.Classifies id act entry) : id = entry.id := by
  cases h <;> rfl

mutual
theorem lowers_exact (ρ : Bmc.CoreGuard.Bindings Sym σ) (p : Path) (e : E M a) (r : Result σ)
    (h : Bmc.CoreVariadic.Lowers ρ p e r) : Exact p e r := by
  cases h with
  | pure => exact ⟨lawful_empty, rfl, by simp [occurrences, Result.empty]⟩
  | action hc =>
    have hf := (Bmc.CoreActionMetadata.classify_iff _ _ _).mp hc
    have hi := classifies_id hf
    refine ⟨lawful_action _, rfl, ?_⟩
    rw [occurrences]
    exact .cons ⟨rfl, congrArg some hi, hi ▸ hf⟩ .nil
  | weak h₁ h₂ =>
    have l := lowers_exact ρ _ _ _ h₁
    have r := lowers_exact ρ _ _ _ h₂
    exact ⟨lawful_seq .weak none l.lawful r.lawful, seq_align .weak l.aligned r.aligned,
      by rw [occurrences]; exact append_matches l.rows r.rows⟩
  | strong h₁ h₂ =>
    have l := lowers_exact ρ _ _ _ h₁
    have r := lowers_exact ρ _ _ _ h₂
    exact ⟨lawful_seq .strong none l.lawful r.lawful, seq_align .strong l.aligned r.aligned,
      by rw [occurrences]; exact append_matches l.rows r.rows⟩
  | weakDirect _ h₁ h₂ =>
    have l := lowers_exact ρ _ _ _ h₁
    have r := lowers_exact ρ _ _ _ h₂
    exact ⟨lawful_seq .weak none l.lawful r.lawful, seq_align .weak l.aligned r.aligned,
      by rw [occurrences]; exact append_matches l.rows r.rows⟩
  | strongDirect _ h₁ h₂ =>
    have l := lowers_exact ρ _ _ _ h₁
    have r := lowers_exact ρ _ _ _ h₂
    exact ⟨lawful_seq .strong none l.lawful r.lawful, seq_align .strong l.aligned r.aligned,
      by rw [occurrences]; exact append_matches l.rows r.rows⟩
  | branch _ h₁ h₂ =>
    have l := lowers_exact ρ _ _ _ h₁
    have r := lowers_exact ρ _ _ _ h₂
    exact ⟨lawful_branch _ _ l.lawful r.lawful,
      by
        simp only [Result.branch, Plan.branch, signatures, List.map_append, sig_guard]
        exact congrArg₂ List.append l.aligned r.aligned,
      by rw [occurrences]; exact append_matches l.rows r.rows⟩
  | let_ _ h =>
    have x := lowers_exact _ _ _ _ h
    exact ⟨x.lawful, x.aligned, by rw [occurrences]; exact x.rows⟩
  | bound h =>
    have x := lowers_exact ρ _ _ _ h
    exact ⟨x.lawful, x.aligned, by rw [occurrences]; exact x.rows⟩
  | par _ hs =>
    obtain ⟨hl, hsigs, hrows⟩ := lowers_arms_exact ρ _ _ _ _ hs
    exact ⟨lawful_par _ hl, hsigs, by rw [occurrences]; exact hrows⟩
termination_by sizeOf e

theorem lowers_arms_exact (ρ : Bmc.CoreGuard.Bindings Sym σ) (p : Path) (i : Nat)
    (xs : List (E M a)) (rs : List (Result σ)) (h : LowersArms ρ p i xs rs) :
    (∀ plan ∈ rs.map Result.plan, Plan.Lawful plan) ∧
      signatures (Result.par rs).rows = (Result.par rs).plan.actions.map signature ∧
      List.Forall₂ RowMatches (armOccurrences p i xs) (Result.par rs).rows := by
  cases h with
  | nil => exact ⟨by simp, rfl, by rw [armOccurrences]; exact .nil⟩
  | cons h₁ hs =>
    have l := lowers_exact ρ _ _ _ h₁
    obtain ⟨hp, hsigs, hrows⟩ := lowers_arms_exact ρ _ _ _ _ hs
    refine ⟨?_, ?_, ?_⟩
    · intro p hp'
      simp only [List.map_cons, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact l.lawful
      · exact hp _ hp'
    · simp only [Result.par, Plan.par, signatures, List.flatMap_cons, List.map_cons, List.map_append]
      exact congrArg₂ List.append l.aligned hsigs
    · rw [armOccurrences]
      exact append_matches l.rows hrows
termination_by sizeOf xs
end

theorem generate_exact (ρ : Bmc.CoreGuard.Bindings Sym σ) (e : E M a) (g : Generated σ)
    (h : Bmc.CoreVariadic.generate ρ e = some g) : Bmc.CoreVariadic.Lowers ρ [] e g.val ∧ Exact [] e g.val := by
  unfold Bmc.CoreVariadic.generate at h
  obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases Option.some.inj h
    exact ⟨r.property, lowers_exact ρ [] e r.val r.property⟩
  · contradiction

theorem seq_order_iff (mode : SeqMode) (drop : Option (Guard σ)) (l r : Plan σ) (i j : ActionId) :
    (i, j) ∈ (Plan.seq mode drop l r).order.order ↔
      (i ∈ l.sequenceSources mode ∧ j ∈ r.order.ids) ∨ (i, j) ∈ l.order.order ∨ (i, j) ∈ r.order.order := by
  simp [Plan.seq, cross, List.mem_flatMap, List.mem_map]

theorem par_order_iff (ps : List (Plan σ)) (i j : ActionId) :
    (i, j) ∈ (Plan.par ps).order.order ↔ ∃ p ∈ ps, (i, j) ∈ p.order.order := by
  simp [Plan.par, List.mem_flatMap, List.mem_map]

theorem source_carrier (p : Plan σ) (deps : DependencyCandidates) :
    (p.sourceInput deps).build.initialActions = [] ∧ allActions (p.sourceInput deps).build = p.actions := by
  simp [Plan.sourceInput, SourceInput.build, allActions]

theorem source_edges (p : Plan σ) (deps : DependencyCandidates) (i j : ActionId) :
    let s := p.sourceInput deps
    ((i, j) ∈ s.build.po ↔ (i, j) ∈ p.order.order ∧ s.threadOf i = s.threadOf j) ∧
    ((i, j) ∈ s.build.asw ↔ (i, j) ∈ p.order.order ∧
      (s.parent (s.threadOf i) = some (s.threadOf j) ∨ s.parent (s.threadOf j) = some (s.threadOf i))) := by
  simp [Plan.sourceInput, SourceInput.build]

theorem ofBinary_lawful (b : Body σ) : (Plan.ofBinary b).Lawful := by
  refine ⟨?_, layout_ids b, layout_next b, layout_parent_keys b⟩
  induction b <;> simp_all [Plan.ofBinary, Body.orderPlan, Body.lowerActions, OrderPlan.join, guardAction, Function.comp_def]

theorem ofBinary_par (l r : Body σ) :
    Plan.ofBinary (.par l r) = Plan.par [Plan.ofBinary l, Plan.ofBinary r] := by
  simp [Plan.ofBinary, Plan.par, Body.lowerActions, Body.orderPlan, OrderPlan.join, Body.layout,
    schedule, forkSlots, Body.freshCount]

theorem schedule_refines (parent next : ThreadId) (bs : List (Body σ)) :
    schedule parent next (bs.map Plan.ofBinary) = Bmc.CoreDirectFork.schedule parent next bs := by
  induction bs generalizing next with
  | nil => rfl
  | cons b bs ih => simp [schedule, Bmc.CoreDirectFork.schedule, Plan.ofBinary, ih]

theorem direct_source_refines (r : Bmc.CoreDirectFork.Raw σ) :
    (Plan.seq r.mode none (Plan.action r.prefixAction) (Plan.par (r.arms.map Plan.ofBinary))).sourceInput
      ⟨[], [], []⟩ = r.sourceInput := by
  cases hm : r.mode <;>
    simp [Plan.sourceInput, Plan.seq, Plan.sequenceSources, Plan.action, Plan.par, Plan.sameThread, Layout.join, Plan.ofBinary,
      Bmc.CoreDirectFork.Raw.prefixAction, Bmc.CoreDirectFork.Raw.sourceInput, Bmc.CoreDirectFork.Raw.layout,
      Bmc.CoreDirectFork.Raw.order, Bmc.CoreDirectFork.Raw.arms, hm, schedule, Bmc.CoreDirectFork.schedule, cross] <;>
    (funext t; cases t <;> rfl)

end Silmaril.Proofs.Cerberus.Bmc.CoreVariadic
