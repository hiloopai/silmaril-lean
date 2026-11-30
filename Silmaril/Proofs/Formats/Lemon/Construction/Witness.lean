module
public import Silmaril.Formats.Lemon.Table.Construction.Witness.Defs

namespace Silmaril.Proofs.Formats.Lemon.Construction

open Silmaril.Formats.Lemon.Table
open Silmaril.Formats.Lemon.Table.Construction

private theorem checkedAt {α : Type} {rows : Array α} {test : Nat → α → Bool}
    (checks : ((List.range' 0 rows.size).all fun i => rows[i]?.any (test i)) = true)
    {s : Nat} {row : α} (atRow : rows[s]? = some row) : test s row = true := by
  have bound := (Array.getElem?_eq_some_iff.mp atRow).1
  simpa [atRow] using List.all_eq_true.mp checks s (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa⟩)

private theorem expansions_sound {g : Grammar} {w : Witness}
    (groups : ∀ {k : Nat} {group : Expansion}, w.groups[k]? = some group → group.items = starts g group.name)
    {kernel : List Dotted} {expansions : List (Nat × Dotted)} {available : List Dotted}
    (checked : checkExpansions g w available expansions = true)
    (grounded : ∀ i ∈ available, Closure g kernel i)
    {i : Dotted} (mem : i ∈ expansions.flatMap
      (fun (k, _) => (w.groups[k]?.map (·.items)).getD [])) : Closure g kernel i := by
  induction expansions generalizing available with
  | nil => simp at mem
  | cons entry rest ih =>
    obtain ⟨k, parent⟩ := entry
    cases hk : w.groups[k]? with
    | none => simp [checkExpansions, hk] at checked
    | some group =>
      simp only [checkExpansions, hk, Bool.and_eq_true, List.any_eq_true,
        decide_eq_true_eq] at checked
      obtain ⟨⟨⟨p, hp, rfl⟩, next⟩, tail⟩ := checked
      have children : ∀ j ∈ group.items, Closure g kernel j := by
        intro j hj
        exact .expand (grounded _ hp) next (groups hk ▸ hj)
      simp only [List.flatMap_cons, hk, Option.map_some, Option.getD_some, List.mem_append] at mem
      rcases mem with here | later
      · exact children _ here
      · exact ih tail (fun j hj => (List.mem_append.mp hj).elim (grounded j) (children j)) later

private theorem mem_insertItem {i j : Dotted} {items : List Dotted} :
    i ∈ insertItem j items ↔ i = j ∨ i ∈ items := by
  induction items with
  | nil => simp [insertItem]
  | cons a tail ih =>
    by_cases h : j.le a <;> simp [insertItem, h, ih, or_left_comm]

@[simp] private theorem mem_sortItems {i : Dotted} {items : List Dotted} :
    i ∈ sortItems items ↔ i ∈ items := by
  induction items with
  | nil => simp [sortItems]
  | cons a tail ih => simpa [sortItems, mem_insertItem] using
      (show i = a ∨ i ∈ sortItems tail ↔ i = a ∨ i ∈ tail from or_congr Iff.rfl ih)

private theorem closure_exact {g : Grammar} {w : Witness} {row : Row}
    (groups : ∀ {k : Nat} {group : Expansion}, w.groups[k]? = some group → group.items = starts g group.name)
    (expands : checkExpansions g w row.kernel row.expansions = true)
    (closed : checkClosed g w row (row.items w) = true)
    (i : Dotted) : i ∈ row.items w ↔ Closure g row.kernel i := by
  constructor
  · simp only [Row.items, mem_sortItems, List.mem_append]
    exact fun h => h.elim Closure.root (expansions_sound groups expands (fun _ => Closure.root))
  · intro hi
    induction hi with
    | root mem => simp [Row.items, mem]
    | expand _ next child ih =>
      have hit := List.all_eq_true.mp closed _ ih
      simp only [next, List.contains_iff_mem, List.mem_filterMap] at hit
      obtain ⟨⟨k, parent⟩, picked, found⟩ := hit
      cases hk : w.groups[k]? with
      | none => simp [hk] at found
      | some group =>
        simp only [hk, Option.map_some, Option.some.injEq] at found
        simp only [Row.items, mem_sortItems, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨(k, parent), picked, by simpa [hk, groups hk, found] using child⟩

public theorem mem_advance {g : Grammar} {items : List Dotted} {slot : Slot} {j : Dotted} :
    j ∈ advance g items slot ↔ ∃ i ∈ items, i.next g = some slot ∧ j = i.advance := by
  simp only [advance, List.mem_filterMap]
  constructor
  · rintro ⟨i, mem, step⟩
    split at step
    next next => exact ⟨i, mem, next, (Option.some.inj step).symm⟩
    next => simp at step
  · rintro ⟨i, mem, next, rfl⟩
    exact ⟨i, mem, by simp [next]⟩

public theorem mem_starts {g : Grammar} {name : String} {i : Dotted} :
    i ∈ starts g name ↔ i.dot = 0 ∧ ∃ p, i.production g = some p ∧ p.lhs = name := by
  simp only [starts, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, r⟩, mem, eq⟩
    split at eq
    next lhs =>
      cases Option.some.inj eq
      exact ⟨rfl, p, by simpa [Dotted.production, List.mem_zipIdx_iff_getElem?] using mem,
        beq_iff_eq.mp lhs⟩
    next => simp at eq
  · rintro ⟨dot, p, atRule, lhs⟩
    exact ⟨(p, i.rule), by simpa [Dotted.production, List.mem_zipIdx_iff_getElem?] using atRule,
      by cases i; simp_all⟩

private theorem closure_valid {g : Grammar} {kernel : List Dotted} {i : Dotted}
    (roots : ∀ j ∈ kernel, j.valid g = true) (closed : Closure g kernel i) : i.valid g = true := by
  cases closed with
  | root mem => exact roots _ mem
  | expand _ _ mem =>
    obtain ⟨dot, p, atRule, _⟩ := mem_starts.mp mem
    simp [Dotted.valid, atRule, dot]

private theorem edges_outgoing {g : Grammar} {w : Witness} {row : Row} {i : Dotted} {slot : Slot}
    (checked : checkEdges g w row (row.items w) = true)
    (mem : i ∈ row.items w) (next : i.next g = some slot) : ∃ t, (slot, t) ∈ row.edges := by
  simp only [checkEdges, Bool.and_eq_true] at checked
  have hit := List.all_eq_true.mp checked.2 i mem
  simp only [next, List.any_eq_true, decide_eq_true_eq] at hit
  obtain ⟨⟨s, t⟩, member, (rfl : s = slot)⟩ := hit
  exact ⟨t, member⟩

private theorem edges_sound {g : Grammar} {w : Witness} {row : Row} {slot : Slot} {t : Nat}
    (checked : checkEdges g w row (row.items w) = true) (edge : (slot, t) ∈ row.edges) :
    advance g (row.items w) slot ≠ [] ∧
      (w.rowAt t).map (·.kernel) = some (advance g (row.items w) slot) := by
  simp only [checkEdges, Bool.and_eq_true] at checked
  have hit := List.all_eq_true.mp checked.1 (slot, t) edge
  simpa using hit

private theorem kernels_unique {w : Witness} {s t : Nat} {a b : Row}
    (atA : w.rowAt s = some a) (atB : w.rowAt t = some b)
    (lookup : ∀ {i : Nat} {r : Row}, w.rowAt i = some r →
      locate w r.kernel 0 w.rowCount w.rowCount = some i)
    (eq : a.kernel = b.kernel) : s = t := by
  have := lookup atA
  rw [eq, lookup atB] at this
  exact Option.some.inj this.symm

private theorem edges_exact {g : Grammar} {w : Witness} {row : Row} {slot : Slot} {t : Nat}
    (checked : checkEdges g w row (row.items w) = true)
    (unique : ∀ {s t : Nat} {a b : Row}, w.rowAt s = some a → w.rowAt t = some b →
      a.kernel = b.kernel → s = t) :
    (slot, t) ∈ row.edges ↔ advance g (row.items w) slot ≠ [] ∧
      (w.rowAt t).map (·.kernel) = some (advance g (row.items w) slot) := by
  refine ⟨edges_sound checked, ?_⟩
  rintro ⟨nonempty, target⟩
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨i, mem, next, _⟩ := mem_advance.mp hj
  obtain ⟨s, edge⟩ := edges_outgoing checked mem next
  have fromEdge := (edges_sound checked edge).2
  cases ha : w.rowAt s with
  | none => simp [ha] at fromEdge
  | some a =>
    cases hb : w.rowAt t with
    | none => simp [hb] at target
    | some b =>
      simp only [ha, hb, Option.map_some, Option.some.injEq] at fromEdge target
      simpa [unique ha hb (fromEdge.trans target.symm)] using edge

private theorem reachable_of_parents {w : Witness}
    (parents : ∀ {s : Nat} {row : Row}, w.rowAt s = some row → checkParent w s row = true)
    {s : Nat} {row : Row} (atRow : w.rowAt s = some row) : Reachable w s := by
  generalize hn : row.depth = n
  induction n using Nat.strongRecOn generalizing s row with
  | ind n ih =>
    by_cases initial : s = w.initial
    · exact initial ▸ Reachable.start
    · have check := parents atRow
      have skip : (s == w.initial) = false := by simp [initial]
      simp only [checkParent, skip, Bool.false_or] at check
      cases hp : w.rowAt row.parent with
      | none => simp [hp] at check
      | some parent =>
        simp only [hp, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
          beq_iff_eq] at check
        obtain ⟨smaller, ⟨⟨slot, target⟩, edge, (rfl : target = s)⟩⟩ := check
        exact .step (ih parent.depth (hn ▸ smaller) hp rfl) hp edge

private theorem dotted_lt_trans {a b c : Dotted}
    (ab : a.lt b = true) (bc : b.lt c = true) : a.lt c = true := by
  simp only [Dotted.lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  omega

private theorem ordered_sound : ∀ {items : List Dotted}, ordered items = true →
    items.Pairwise (fun a b => a.lt b)
  | [] , _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [ordered, Bool.and_eq_true] at h
    have tail := ordered_sound h.2
    refine .cons (fun c hc => ?_) tail
    rcases List.mem_cons.mp hc with rfl | mem
    · exact h.1
    · exact dotted_lt_trans h.1 ((List.pairwise_cons.mp tail).1 c mem)

private structure RowChecks (g : Grammar) (w : Witness) (s : Nat) (row : Row) : Prop where
  nonempty : row.kernel ≠ []
  kernelOrder : ordered row.kernel = true
  itemOrder : ordered (row.items w) = true
  edgeDistinct : row.edges.Nodup
  valid : ∀ i ∈ row.kernel, i.valid g = true
  locate : locate w row.kernel 0 w.rowCount w.rowCount = some s
  parent : checkParent w s row = true
  expansions : checkExpansions g w row.kernel row.expansions = true
  closed : checkClosed g w row (row.items w) = true
  edges : checkEdges g w row (row.items w) = true

private theorem row_checks {g : Grammar} {w : Witness} {s : Nat} {row : Row}
    (checks : checkRow g w s row = true) : RowChecks g w s row := by
  simp only [checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at checks
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨nonempty, kernelOrder⟩, itemOrder⟩, edgeDistinct⟩, valid⟩,
    locate⟩, parent⟩, expansions⟩, closed⟩, edges⟩ := checks
  exact ⟨by simpa using nonempty, kernelOrder, itemOrder, edgeDistinct, valid, locate, parent,
    expansions, closed, edges⟩

public theorem exact_of_checks {g : Grammar} {w : Witness}
    (initial : checkInitial g w = true)
    (groups : checkGroups g w 0 w.groups.size = true)
    (rows : checkRows g w 0 w.rowCount = true) : Exact g w := by
  have group {k : Nat} {entry : Expansion} (atEntry : w.groups[k]? = some entry) :
      entry.items = starts g entry.name :=
    of_decide_eq_true (checkedAt groups atEntry)
  have hit {s : Nat} (bound : s < w.rowCount) :=
    List.all_eq_true.mp rows s (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa⟩)
  have check {s : Nat} {row : Row} (atRow : w.rowAt s = some row) : RowChecks g w s row := by
    have bound : s < w.rowCount := by
      by_cases h : s < w.rowCount
      · exact h
      · simp [Witness.rowAt, h] at atRow
    exact row_checks (by simpa [atRow] using hit bound)
  have unique {s t : Nat} {a b : Row} (atA : w.rowAt s = some a) (atB : w.rowAt t = some b) :=
    kernels_unique atA atB (check · |>.locate)
  exact {
    initial := of_decide_eq_true initial
    total := by
      intro s bound
      have checked := hit bound
      cases h : w.rowAt s with
      | none => simp [h] at checked
      | some row => exact ⟨row, rfl⟩
    kernels := unique
    nonempty := (check · |>.nonempty)
    kernelOrder := fun h => ordered_sound (check h).kernelOrder
    itemOrder := fun h => ordered_sound (check h).itemOrder
    edgeDistinct := (check · |>.edgeDistinct)
    reachable := reachable_of_parents (check · |>.parent)
    valid := fun h mem => closure_valid (check h).valid
      ((closure_exact group (check h).expansions (check h).closed _).mp mem)
    closure := fun h => closure_exact group (check h).expansions (check h).closed _
    edges := fun h => edges_exact (check h).edges unique
    outgoing := fun h => edges_outgoing (check h).edges }

public theorem checkGroups_append {g : Grammar} {w : Witness} {start left right : Nat}
    (first : checkGroups g w start left = true)
    (last : checkGroups g w (start + left) right = true) :
    checkGroups g w start (left + right) = true := by
  unfold checkGroups at *
  rw [← List.range'_append_1, List.all_append, first, last]
  rfl

public theorem checkRows_append {g : Grammar} {w : Witness} {start left right : Nat}
    (first : checkRows g w start left = true)
    (last : checkRows g w (start + left) right = true) :
    checkRows g w start (left + right) = true := by
  unfold checkRows at *
  rw [← List.range'_append_1, List.all_append, first, last]
  rfl

end Silmaril.Proofs.Formats.Lemon.Construction
