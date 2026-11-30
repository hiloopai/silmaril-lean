module
public import Silmaril.Formats.Lemon.Table.Construction.Actions.Defs

namespace Silmaril.Proofs.Formats.Lemon.Construction.Actions

open Silmaril.Formats.Lemon.Table
open Silmaril.Formats.Lemon.Table.Construction
open Silmaril.Formats.Lemon.Table.Construction.Actions

private theorem increasing_sound : ∀ {xs : List Nat}, increasing xs = true →
    xs.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have tail := increasing_sound h.2
    refine .cons (fun c hc => ?_) tail
    rcases List.mem_cons.mp hc with rfl | later
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp tail).1 c later)

private theorem decode_codes {symbols : Array Key} (unique : symbols.toList.Nodup)
    {codes : List Nat} {keys : List Key}
    (decoded : codes.mapM (fun code => symbols[code]?) = some keys) :
    keys.map symbols.toList.idxOf = codes := by
  induction codes generalizing keys with
  | nil => simp_all
  | cons i rest ih =>
    cases atCode : symbols[i]? with
    | none => simp [List.mapM_cons, atCode] at decoded
    | some key =>
      cases atRest : rest.mapM (fun code => symbols[code]?) with
      | none => simp [List.mapM_cons, atCode, atRest] at decoded
      | some tail =>
        simp [List.mapM_cons, atCode, atRest] at decoded
        subst keys
        obtain ⟨hi, eq⟩ := Array.getElem?_eq_some_iff.mp atCode
        have code : symbols.toList.idxOf key = i := by
          rw [← eq]
          exact unique.idxOf_getElem i (by simpa using hi)
        simp [code, ih atRest]

private theorem cells_of_map (key label : Key) (actions : List Action) :
    atKey (actions.map (fun a => (label, a))) key = if label = key then actions else [] := by
  by_cases same : label = key <;> simp [atKey, List.filterMap_map, Function.comp_def, same]

private theorem lookup_flat {keys : List Key} (unique : keys.Nodup) (f : Key → List Action)
    (key : Key) :
    atKey (keys.flatMap (fun label => (f label).map (fun action => (label, action)))) key =
      if key ∈ keys then f key else [] := by
  induction keys with
  | nil => simp [atKey]
  | cons current tail ih =>
    have ⟨missing, tailUnique⟩ := List.nodup_cons.mp unique
    change atKey ((f current).map _ ++ tail.flatMap _) key = _
    have append (a b : List LogicalCell) : atKey (a ++ b) key = atKey a key ++ atKey b key :=
      List.filterMap_append
    rw [append, cells_of_map, ih tailUnique]
    by_cases same : current = key
    · subst current
      simp [missing]
    · simp [same, Ne.symm same]

private theorem no_candidates {keys : List Key} {raw : List (Key × Candidate)}
    (covered : ∀ entry ∈ raw, entry.1 ∈ keys) {key : Key} (missing : key ∉ keys) :
    atKey raw key = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨name, candidate⟩ present
  have diff : name ≠ key := fun eq => missing (eq ▸ covered (name, candidate) present)
  simp [diff]

private theorem ordered_flat (symbols : List Key) (f : Key → List Action)
    {keys : List Key} (order : keys.Pairwise (fun a b => symbols.idxOf a < symbols.idxOf b)) :
    (keys.flatMap (fun key => (f key).map (fun action => (key, action)))).Pairwise
      (fun a b => symbols.idxOf a.1 ≤ symbols.idxOf b.1) := by
  induction keys with
  | nil => simp
  | cons key tail ih =>
    obtain ⟨head, next⟩ := List.pairwise_cons.mp order
    apply List.pairwise_append.mpr
    refine ⟨?_, ih next, ?_⟩
    · apply List.pairwise_iff_getElem.mpr
      simp
    · intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨label, mem, rest⟩ := List.mem_flatMap.mp hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp rest
      exact Nat.le_of_lt (head label mem)

private theorem row_sound {g : Grammar} {w : ActionWitness} {raw : List (Key × Candidate)}
    {row : RowWitness} (unique : w.symbols.toList.Nodup) (check : checkRow g w raw row = true) :
    row.cells.Pairwise (fun a b => w.symbols.toList.idxOf a.1 ≤ w.symbols.toList.idxOf b.1) ∧
      ∀ key, supported (atKey raw key) = true ∧
        atKey row.cells key = survivors g key (atKey raw key) := by
  cases decoded : row.keys.mapM (fun code => w.symbols[code]?) with
  | none => simp [Actions.checkRow, decoded] at check
  | some keys =>
    simp only [Actions.checkRow, decoded, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.contains_iff_mem] at check
    obtain ⟨codes, ⟨covered, shapes⟩, cells⟩ := check
    have keyOrder : keys.Pairwise (fun a b => w.symbols.toList.idxOf a < w.symbols.toList.idxOf b) :=
      List.pairwise_map.mp (decode_codes unique decoded ▸ increasing_sound codes)
    have keyUnique : keys.Nodup := by
      apply keyOrder.imp
      intro a b lt eq
      subst b
      exact Nat.lt_irrefl _ lt
    refine ⟨cells ▸ ordered_flat _ _ keyOrder, ?_⟩
    intro key
    rw [cells, lookup_flat keyUnique]
    by_cases here : key ∈ keys
    · exact ⟨shapes key here, ite_eq_left here⟩
    · have empty := no_candidates covered here
      simp [here, empty, survivors, resolve, supported]

public theorem rows_at (w : ActionWitness) (state : Nat) :
    w.rows[state]? = if state < w.rowCount then
      some ((w.rowAt state).map (·.cells) |>.getD []) else none := by
  simp [ActionWitness.rows, Array.getElem?_ofFn]

public theorem exact_of_checks {g : Grammar} {lr : Witness} {graph : Propagation.Witness}
    {w : ActionWitness} (header : checkHeader g lr w = true)
    (rows : checkRows g lr graph w 0 lr.rowCount = true) : Exact g lr graph w := by
  simp only [checkHeader, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at header
  obtain ⟨⟨⟨count, unique⟩, symbols⟩, order⟩ := header
  have checkedAt {s : Nat} (bound : s < lr.rowCount) :=
    List.all_eq_true.mp rows s (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa⟩)
  have localRow {s : Nat} {row : Row} (bound : s < lr.rowCount) (source : lr.rowAt s = some row) :
      ∃ r, w.rowAt s = some r ∧ checkRow g w (candidates g lr graph s row) r = true := by
    have test := checkedAt bound
    cases hw : w.rowAt s with
    | none => simp [source, hw] at test
    | some r => exact ⟨r, rfl, by simpa [source, hw] using test⟩
  refine ⟨by simpa [ActionWitness.rows], unique, symbols, increasing_sound order, ?_, ?_, ?_⟩
  · intro s row found
    by_cases bound : s < lr.rowCount
    · cases source : lr.rowAt s with
      | none => have := checkedAt bound; simp [source] at this
      | some src =>
        obtain ⟨r, witness, hit⟩ := localRow bound source
        have eq : r.cells = row := by simpa [rows_at, count, bound, witness] using found
        rw [← eq]
        exact (row_sound unique hit).1
    · simp [rows_at, count, bound] at found
  · intro s row source key
    by_cases bound : s < lr.rowCount
    · obtain ⟨_, _, check⟩ := localRow bound source
      exact ((row_sound unique check).2 key).1
    · simp [Witness.rowAt, bound] at source
  · intro s key
    by_cases bound : s < lr.rowCount
    · cases source : lr.rowAt s with
      | none => have := checkedAt bound; simp [source] at this
      | some src =>
        obtain ⟨r, witness, hit⟩ := localRow bound source
        simpa [rows_at, count, bound, witness, sourceCell, source] using
          ((row_sound unique hit).2 key).2
    · simp [rows_at, count, bound, sourceCell, Witness.rowAt, atKey]

private theorem compareLater_bound (token : Option Priority) (first : Candidate)
    (rest : List Candidate) : (compareLater token first rest).2.length ≤ rest.length := by
  induction rest generalizing first with
  | nil => simp [compareLater]
  | cons second tail ih =>
    cases pair : comparePair token first second with
    | mk left right =>
      cases left with
      | none => cases right <;> simp [compareLater, pair] <;> omega
      | some next =>
        have bound := ih next
        cases right <;> simp [compareLater, pair] <;> omega

private theorem resolve_sound (token : Option Priority) (fuel : Nat) (pending : List Candidate)
    (bound : pending.length ≤ fuel) : Resolution token pending (resolve token fuel pending) := by
  induction fuel generalizing pending with
  | zero =>
    cases pending with
    | nil => exact .nil
    | cons _ _ => simp at bound
  | succ n ih =>
    cases pending with
    | nil => exact .nil
    | cons first rest =>
      change Resolution token (first :: rest)
        (((compareLater token first rest).1.map Candidate.action).toList ++
          resolve token n (compareLater token first rest).2)
      apply Resolution.next
      apply ih
      have smaller := compareLater_bound token first rest
      simp at bound
      omega

private theorem resolution_unique {token : Option Priority} {pending : List Candidate}
    {a b : List Action} (left : Resolution token pending a) (right : Resolution token pending b) :
    a = b := by
  induction left generalizing b with
  | nil => cases right; rfl
  | next _ ih =>
    cases right with
    | next next => rw [ih next]

public theorem survivors_exact (g : Grammar) (key : Key) (pending : List Candidate)
    (actions : List Action) :
    survivors g key pending = actions ↔ Resolution (tokenPriority g key) pending actions := by
  have correct := resolve_sound (tokenPriority g key) pending.length pending (Nat.le_refl _)
  exact ⟨fun h => h ▸ correct, resolution_unique correct⟩

public theorem shift_candidate {row : Row} {key : Key} {target : Nat} :
    (key, .shift target) ∈ shiftCandidates row ↔
      ∃ slot, (slot, target) ∈ row.edges ∧ key ∈ shiftKeys slot := by
  simp only [shiftCandidates, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq,
    Candidate.shift.injEq]
  constructor
  · rintro ⟨slot, _, edge, _, keyMem, rfl, rfl⟩
    exact ⟨slot, edge, keyMem⟩
  · rintro ⟨slot, edge, keyMem⟩
    exact ⟨slot, target, edge, key, keyMem, rfl, rfl⟩

public theorem accept_candidate {g : Grammar} {lr : Witness} {state : Nat} {key : Key} :
    (key, .accept) ∈ acceptCandidates g lr state ↔
      state = lr.initial ∧ key = .nonterminal g.start := by
  by_cases initial : state = lr.initial
  · subst state
    simp [acceptCandidates]
  · simp [acceptCandidates, initial]

public theorem reduction_candidate {g : Grammar} {lr : Witness} {graph : Propagation.Witness}
    {first : First.Witness}
    (lookahead : ∀ a bit, graph.contains a bit = true ↔ Lookahead.Derives g lr first a bit)
    {state : Nat} {row : Row} {key : Key} {rule : RuleId} {priority : Option Priority} :
    (key, .reduce rule priority) ∈ reductionCandidates g lr graph state row ↔
      ∃ (index bit : Nat) (item : Dotted) (p : Production),
        (row.items lr)[index]? = some item ∧ item.production g = some p ∧
        item.dot = p.rhs.size ∧ p.id = rule ∧
        p.precedenceToken.bind (fun token => g.priorities.lookup token) = priority ∧
        (terminalKeys g)[bit]? = some key ∧ Lookahead.Derives g lr first ⟨state, index⟩ bit := by
  have bit_true (index bit : Nat) :
      (((graph.nodeAt ⟨state, index⟩).map Propagation.Node.bits).getD 0).testBit bit = true ↔
        Lookahead.Derives g lr first ⟨state, index⟩ bit := by
    rw [← lookahead]
    cases h : graph.nodeAt ⟨state, index⟩ <;> simp [Propagation.Witness.contains, h]
  simp only [reductionCandidates, List.mem_flatMap]
  constructor
  · rintro ⟨⟨item, index⟩, mem, found⟩
    cases pAt : item.production g with
    | none => simp [pAt] at found
    | some p =>
      by_cases complete : item.dot = p.rhs.size
      · simp only [pAt, complete, beq_self_eq_true, ↓reduceIte, List.mem_filterMap] at found
        obtain ⟨⟨terminal, bit⟩, named, chosen⟩ := found
        split at chosen
        next hit =>
          simp only [Option.some.injEq, Prod.mk.injEq, Candidate.reduce.injEq] at chosen
          obtain ⟨rfl, id, prec⟩ := chosen
          exact ⟨index, bit, item, p, List.mk_mem_zipIdx_iff_getElem?.mp mem, pAt,
            complete, id, prec, List.mk_mem_zipIdx_iff_getElem?.mp named, (bit_true _ _).mp hit⟩
        next => simp at chosen
      · simp [pAt, complete] at found
  · rintro ⟨index, bit, item, p, mem, pAt, complete, rfl, rfl, named, hit⟩
    refine ⟨(item, index), List.mk_mem_zipIdx_iff_getElem?.mpr mem, ?_⟩
    simp only [pAt, complete, beq_self_eq_true, ↓reduceIte, List.mem_filterMap]
    exact ⟨(key, bit), List.mk_mem_zipIdx_iff_getElem?.mpr named, by simp [(bit_true _ _).mpr hit]⟩

public theorem complete_occurrence_order {g : Grammar} {a b : Dotted} {p q : Production}
    (order : (g.rules.toList.map (·.id.occurrence)).Pairwise (· < ·))
    (positions : a.lt b = true)
    (ap : a.production g = some p) (bp : b.production g = some q)
    (adot : a.dot = p.rhs.size) (bdot : b.dot = q.rhs.size) :
    p.id.occurrence < q.id.occurrence := by
  have h : a.rule < b.rule := by
    simp only [Dotted.lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      at positions
    rcases positions with earlier | ⟨same, dot⟩
    · exact earlier
    · have eq : p = q := by
        have lhs := ap
        simp only [Dotted.production] at lhs bp
        rw [same, bp] at lhs
        exact (Option.some.inj lhs).symm
      subst q
      omega
  obtain ⟨ai, pa⟩ := Array.getElem?_eq_some_iff.mp ap
  obtain ⟨bi, pb⟩ := Array.getElem?_eq_some_iff.mp bp
  have h₁ : a.rule < (g.rules.toList.map (·.id.occurrence)).length := by simpa using ai
  have h₂ : b.rule < (g.rules.toList.map (·.id.occurrence)).length := by simpa using bi
  simpa [pa, pb] using List.pairwise_iff_getElem.mp order a.rule b.rule h₁ h₂ h

public theorem checkRows_append {g : Grammar} {lr : Witness} {graph : Propagation.Witness}
    {w : ActionWitness} {start left right : Nat}
    (first : checkRows g lr graph w start left = true)
    (last : checkRows g lr graph w (start + left) right = true) :
    checkRows g lr graph w start (left + right) = true := by
  unfold Actions.checkRows at *
  rw [← List.range'_append_1, List.all_append, first, last]
  rfl

end Silmaril.Proofs.Formats.Lemon.Construction.Actions
