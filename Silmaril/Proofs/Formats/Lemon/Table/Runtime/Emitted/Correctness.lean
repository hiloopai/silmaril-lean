module
public import Silmaril.Formats.Lemon.Table.Runtime.Emitted.Defs

namespace Silmaril.Formats.Lemon.Table.Runtime.Emitted

public theorem scan_lookup (first count symbol : Nat) (slots : List (Nat × Nat)) :
    (scan first count slots).lookup symbol =
      if first ≤ symbol ∧ symbol < first + count then do
        let (action, tag) ← slots[symbol - first]?
        if tag == symbol then some action else none
      else none := by
  induction count generalizing first slots with
  | zero =>
    have outside : ¬ (first ≤ symbol ∧ symbol < first + 0) := by omega
    rw [scan, ite_eq_right outside]
    rfl
  | succ count ih =>
    cases slots with
    | nil => simp [scan]
    | cons cell tail =>
      obtain ⟨action, tag⟩ := cell
      by_cases same : symbol = first
      · subst symbol
        have inside : first < first + (count + 1) := by omega
        by_cases hit : tag = first
        · simp [scan, hit, inside]
        · have outside : ¬ first + 1 ≤ first := by omega
          simp [scan, hit, inside, ih, outside]
      · have skip : (scan first (count + 1) ((action, tag) :: tail)).lookup symbol =
            (scan (first + 1) count tail).lookup symbol := by
          rw [scan]
          have unequal : (symbol == first) = false := by simp [same]
          by_cases hit : tag = first <;> simp [hit, List.lookup_cons, unequal]
        rw [skip, ih]
        by_cases inside : first ≤ symbol ∧ symbol < first + (count + 1)
        · have insideTail : first + 1 ≤ symbol ∧ symbol < first + 1 + count := by omega
          have index : symbol - first = (symbol - (first + 1)) + 1 := by omega
          simp [inside, insideTail, index]
        · have outsideTail : ¬ (first + 1 ≤ symbol ∧ symbol < first + 1 + count) := by omega
          simp [inside, outsideTail]

public theorem window_lookup (source : PackedSource) (offset : Int) (lo hi symbol : Nat)
    (hlo : lo ≤ symbol) (hhi : symbol < hi) :
    (source.window offset lo hi).lookup symbol = source.slot offset symbol := by
  unfold PackedSource.window PackedSource.slot
  rw [scan_lookup]
  let first := max lo (-offset).toNat
  change (if first ≤ symbol ∧ symbol < first + (hi - first) then _ else _) = _
  by_cases negative : offset + (symbol : Int) < 0
  · have outside : ¬ first ≤ symbol := by
      have bound : (-offset).toNat ≤ first := Nat.le_max_right _ _
      omega
    simp [negative, outside]
  · have hfirst : first ≤ symbol := Nat.max_le.mpr ⟨hlo, by omega⟩
    have inside : first ≤ symbol ∧ symbol < first + (hi - first) := ⟨hfirst, by omega⟩
    have index : (offset + (first : Int)).toNat + (symbol - first) =
        (offset + (symbol : Int)).toNat := by
      have bound : (-offset).toNat ≤ first := Nat.le_max_right _ _
      omega
    rw [ite_eq_left inside, ite_eq_right negative, List.getElem?_drop, index]

private theorem outside_window (source : PackedSource) (offset : Int) (lo hi symbol : Nat)
    (outside : symbol < lo ∨ hi ≤ symbol) :
    (source.window offset lo hi).lookup symbol = none := by
  unfold PackedSource.window
  rw [scan_lookup]
  have loFirst : lo ≤ max lo (-offset).toNat := Nat.le_max_left _ _
  have outsideScan : ¬ (max lo (-offset).toNat ≤ symbol ∧
      symbol < max lo (-offset).toNat + (hi - max lo (-offset).toNat)) := by omega
  rw [ite_eq_right outsideScan]

private theorem lookup_decoded (decode : Nat → Option Decision) (query : Nat)
    (cells : List (Nat × Nat)) (decoded : List (Nat × Decision))
    (good : cells.mapM (fun cell => (decode cell.2).bind fun value => some (cell.1, value)) = some decoded) :
    decoded.lookup query = (cells.lookup query).bind decode := by
  induction cells generalizing decoded with
  | nil =>
    obtain rfl : [] = decoded := by simpa using good
    rfl
  | cons cell rest ih =>
    obtain ⟨symbol, code⟩ := cell
    cases action : decode code with
    | none => simp [action] at good
    | some value =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, action, Option.bind_some] at good
      cases tail : rest.mapM (fun cell => (decode cell.2).bind fun value => some (cell.1, value)) with
      | none => rw [tail] at good; contradiction
      | some tailValues =>
        obtain rfl : (symbol, value) :: tailValues = decoded := by
          rw [tail] at good
          exact Option.some.inj good
        cases same : query == symbol
        · simp [List.lookup_cons, same, ih _ tail]
        · simp [List.lookup_cons, same, action]

public theorem decodeRow_lookup (source : PackedSource) (row : PackedRow) (decoded : SparseRow)
    (good : source.decodeRow row = some decoded) (symbol : Nat) :
    decoded.cells.lookup symbol =
      (if symbol < source.terminals then source.slot row.shiftOffset symbol
       else if symbol < source.symbols.size then source.gotoCode row symbol else none).bind
         source.decode := by
  let terminals := source.window row.shiftOffset 0 source.terminals
  let gotos := (row.gotoOffset.map fun offset =>
    source.window offset source.terminals source.symbols.size).getD []
  let translate := fun (cell : Nat × Nat) =>
    (source.decode cell.2).bind fun value => some (cell.1, value)
  change (do
    let cells ← (terminals ++ gotos).mapM translate
    return ⟨row.state, ← source.decode row.default, cells⟩) = some decoded at good
  cases cells : (terminals ++ gotos).mapM translate with
  | none => simp [cells] at good
  | some values =>
    cases base : source.decode row.default with
    | none => simp [cells, base] at good
    | some value =>
      obtain rfl : ⟨row.state, value, values⟩ = decoded := by simpa [cells, base] using good
      rw [lookup_decoded source.decode symbol _ _ cells, List.lookup_append]
      by_cases terminal : symbol < source.terminals
      · rw [show terminals.lookup symbol = source.slot row.shiftOffset symbol from
          window_lookup source row.shiftOffset 0 source.terminals symbol (Nat.zero_le _) terminal]
        have miss : gotos.lookup symbol = none := by
          dsimp [gotos]
          cases row.gotoOffset with
          | none => rfl
          | some offset => exact outside_window source offset _ _ _ (.inl terminal)
        simp [terminal, miss]
      · rw [show terminals.lookup symbol = none from
          outside_window source row.shiftOffset 0 source.terminals symbol
            (.inr (Nat.le_of_not_gt terminal))]
        simp only [Option.none_or, ite_eq_right terminal]
        by_cases nonterminal : symbol < source.symbols.size
        · rw [ite_eq_left nonterminal]
          congr 1
          dsimp [gotos, PackedSource.gotoCode]
          cases row.gotoOffset with
          | none => rfl
          | some offset =>
            exact window_lookup source offset _ _ _ (Nat.le_of_not_gt terminal) nonterminal
        · rw [ite_eq_right nonterminal]
          have miss : gotos.lookup symbol = none := by
            dsimp [gotos]
            cases row.gotoOffset with
            | none => rfl
            | some offset =>
              exact outside_window source offset _ _ _ (.inr (Nat.le_of_not_gt nonterminal))
          rw [miss]

private theorem lookup_perm {α β : Type} [BEq α] [LawfulBEq α]
    (key : α) {xs ys : List (α × β)} (perm : xs.Perm ys)
    (unique : (xs.map Prod.fst).Nodup) :
    xs.lookup key = ys.lookup key := by
  induction perm with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨k, value⟩ := head
    simp only [List.lookup_cons]
    cases key == k
    · exact ih (List.nodup_cons.mp unique).2
    · rfl
  | swap left right rest =>
    obtain ⟨k, value⟩ := left
    obtain ⟨k', value'⟩ := right
    simp only [List.lookup_cons]
    have unequal : k' ≠ k := by
      intro eq
      exact (List.nodup_cons.mp unique).1 (by simp [eq])
    cases h : key == k <;> cases h' : key == k' <;> try rfl
    exact (unequal ((beq_iff_eq.mp h').symm.trans (beq_iff_eq.mp h))).elim
  | trans begin middle ihBegin ihMiddle =>
    exact (ihBegin unique).trans (ihMiddle ((begin.map Prod.fst).nodup_iff.mp unique))

private theorem insertOrdered_perm {α : Type} (before : α → α → Bool)
    (value : α) (entries : List α) :
    (insertOrdered before value entries).Perm (value :: entries) := by
  induction entries with
  | nil => rfl
  | cons first rest ih =>
    rw [insertOrdered]
    split
    · rfl
    · exact (ih.cons first).trans (.swap value first rest)

private theorem orderBy_perm {α : Type} (before : α → α → Bool) (entries : List α) :
    (orderBy before entries).Perm entries := by
  induction entries with
  | nil => rfl
  | cons first rest ih => exact (insertOrdered_perm before first _).trans (ih.cons first)

private theorem canonical_fallback_lookup (snapshot : Snapshot) (name : String)
    (unique : (snapshot.fallback.map Prod.fst).Nodup) :
    snapshot.canonical.fallback.lookup name = snapshot.fallback.lookup name :=
  (lookup_perm name (orderBy_perm _ _).symm unique).symm

public theorem canonical_machine {T V : Type} (snapshot : Snapshot)
    (unique : (snapshot.fallback.map Prod.fst).Nodup) (grammar : Grammar)
    (shiftValue : T → V) :
    (snapshot.pushTable grammar).machine shiftValue =
      (snapshot.tables.forPush grammar).machine shiftValue := by
  let canonical := snapshot.pushTable grammar
  let original := snapshot.tables.forPush grammar
  have terminals : canonical.tables.terminal = original.tables.terminal := by
    funext control input
    have rowEq : canonical.tables.rows = original.tables.rows := rfl
    have directEq : canonical.tables.direct = original.tables.direct := rfl
    have codesEq : canonical.tables.codes = original.tables.codes := rfl
    have wildcardEq : canonical.tables.wildcard = original.tables.wildcard := rfl
    have fallbackEq : ∀ name, canonical.tables.fallback.lookup name =
        original.tables.fallback.lookup name := fun name =>
      canonical_fallback_lookup snapshot name unique
    cases control with
    | pending rule => rfl
    | state id =>
      simp only [Tables.terminal, terminalLookup, rowEq, directEq, codesEq, wildcardEq]
      cases input <;> simp only [effectiveLookup, fallbackEq]
  have queries : canonical.queries = original.queries := by
    unfold PushTable.queries
    rw [terminals]
    rfl
  exact congrArg (fun table => table.machine shiftValue) queries

end Silmaril.Formats.Lemon.Table.Runtime.Emitted
