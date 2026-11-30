module
public import Silmaril.Formats.Lemon.Table.Construction.First.Defs

namespace Silmaril.Proofs.Formats.Lemon.Construction.First

open Silmaril.Formats.Lemon.Table
open Silmaril.Formats.Lemon.Table.Construction.First

private theorem checkedAt {α : Type} {xs : Array α} {test : α → Bool}
    (checks : ((List.range' 0 xs.size).all fun k => xs[k]?.any test) = true)
    {a : α} (mem : a ∈ xs) : test a = true := by
  obtain ⟨k, atK⟩ := Array.mem_iff_getElem?.mp mem
  have bound := (Array.getElem?_eq_some_iff.mp atK).1
  simpa [atK] using List.all_eq_true.mp checks k (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa⟩)

private theorem entry_found {w : Witness} {name : String} {entry : Entry}
    (found : w.entry name = some entry) : entry ∈ w.entries ∧ entry.name = name := by
  have eq : (entry.name == name) = true := List.find?_some (p := fun e : Entry => e.name == name) found
  exact ⟨by simpa using List.mem_of_find?_eq_some found, beq_iff_eq.mp eq⟩

private theorem nullable_checked {g : Grammar} {w : Witness}
    (checks : checkEntries g w 0 w.entries.size = true) {name : String} {fact : NullableFact}
    (found : w.nullableFact name = some fact) : checkNullable g w name fact = true := by
  cases e : w.entry name with
  | none => simp [Witness.nullableFact, e] at found
  | some entry =>
    have result := checkedAt checks (entry_found e).1
    simp only [Witness.nullableFact, e, Option.bind_some] at found
    simpa only [checkEntry, found, Bool.and_eq_true, (entry_found e).2] using
      (show (match entry.nullable with
        | none => true
        | some f => checkNullable g w entry.name f) = true from
        (Bool.and_eq_true_iff.mp result).1)

private theorem token_found {w : Witness} {name token : String} {fact : TokenFact}
    (found : w.tokenFact name token = some fact) :
    fact ∈ w.tokenFacts name ∧ fact.token = token := by
  have eq : (fact.token == token) = true :=
    List.find?_some (p := fun f : TokenFact => f.token == token) found
  exact ⟨List.mem_of_find?_eq_some found, beq_iff_eq.mp eq⟩

private theorem token_checked {g : Grammar} {w : Witness}
    (checks : checkEntries g w 0 w.entries.size = true) {name token : String} {fact : TokenFact}
    (found : w.tokenFact name token = some fact) : checkToken g w name fact = true := by
  have member := (token_found found).1
  cases e : w.entry name with
  | none => simp [Witness.tokenFacts, e] at member
  | some entry =>
    have result := checkedAt checks (entry_found e).1
    have all := (Bool.and_eq_true_iff.mp result).2
    exact (entry_found e).2 ▸ List.all_eq_true.mp all fact
      (by simpa [Witness.tokenFacts, e] using member)

private theorem nullable_sound {g : Grammar} {w : Witness}
    (checks : checkEntries g w 0 w.entries.size = true) {name : String} {fact : NullableFact}
    (found : w.nullableFact name = some fact) : Nullable g name := by
  generalize rank : fact.rank = n
  induction n using Nat.strongRecOn generalizing name fact with
  | ind n ih =>
    have test := nullable_checked checks found
    cases rp : g.rules[fact.rule]? with
    | none => simp [checkNullable, rp] at test
    | some p =>
      simp only [checkNullable, rp, Option.any_some, Bool.and_eq_true, beq_iff_eq] at test
      obtain ⟨lhs, premises⟩ := test
      have checked := List.all_eq_true.mp premises
      rw [← lhs]
      refine .rule (by simpa using Array.mem_iff_getElem?.mpr ⟨_, rp⟩) ?_ ?_
      · intro slot mem
        have h := checked slot mem
        cases slot <;> simp_all [nullableSlot]
      · intro child mem
        have h := checked (.nonterminal child) mem
        cases earlier : w.nullableFact child with
        | none => simp [nullableSlot, earlier] at h
        | some prior =>
          simp only [nullableSlot, earlier, Option.any_some, decide_eq_true_eq] at h
          exact ih prior.rank (rank ▸ h) earlier rfl

private theorem nullable_exact {g : Grammar} {w : Witness}
    (entries : checkEntries g w 0 w.entries.size = true)
    (rules : checkRules g w 0 g.rules.size = true) (name : String) :
    w.nullable name = true ↔ Nullable g name := by
  constructor
  · intro h
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp h
    exact nullable_sound entries found
  · intro h
    induction h with
    | @rule p mem shape _ ih =>
      have checked := checkedAt rules (by simpa using mem)
      have rhs : nullableSuffix w p.rhs.toList = true := by
        apply List.all_eq_true.mpr
        intro slot hs
        obtain ⟨child, rfl⟩ := shape slot hs
        exact ih child hs
      simpa [checkRule, rhs] using (Bool.and_eq_true_iff.mp checked).1

private theorem prefix_exact {g : Grammar} {w : Witness}
    (nullable : ∀ name, w.nullable name = true ↔ Nullable g name)
    {rhs : List Slot} {slot : Slot} : slot ∈ prefixSlots w rhs ↔ PrefixSlot g rhs slot := by
  constructor
  · induction rhs with
    | nil => simp [prefixSlots]
    | cons head tail ih =>
      intro h
      simp only [prefixSlots, List.mem_cons] at h
      rcases h with rfl | rest
      · exact .head
      · split at rest
        next test =>
          cases head with
          | nonterminal name => exact .skip ((nullable name).mp test) (ih rest)
          | terminal _ => cases test
          | multiTerminal _ => cases test
        next => simp at rest
  · intro h
    induction h with
    | head => simp [prefixSlots]
    | skip h _ ih => simp [prefixSlots, nullableSlot, (nullable _).mpr h, ih]

private theorem token_sound {g : Grammar} {w : Witness}
    (entries : checkEntries g w 0 w.entries.size = true)
    (nullable : ∀ name, w.nullable name = true ↔ Nullable g name)
    {name token : String} {fact : TokenFact}
    (found : w.tokenFact name token = some fact) : Derives g name token := by
  generalize rank : fact.rank = n
  induction n using Nat.strongRecOn generalizing name token fact with
  | ind n ih =>
    have test := token_checked entries found
    have tokenEq := (token_found found).2
    cases rp : g.rules[fact.rule]? with
    | none => simp [checkToken, rp] at test
    | some p =>
      simp only [checkToken, rp, Option.any_some, Bool.and_eq_true, beq_iff_eq] at test
      obtain ⟨lhs, localTest⟩ := test
      have mem : p ∈ g.rules.toList := by simpa using Array.mem_iff_getElem?.mpr ⟨_, rp⟩
      cases hs : (prefixSlots w p.rhs.toList)[fact.slot]? with
      | none => simp [hs] at localTest
      | some slot =>
        have slotMem := (prefix_exact nullable).mp (List.mem_iff_getElem?.mpr ⟨_, hs⟩)
        rw [← lhs, ← tokenEq]
        cases slot with
        | nonterminal child =>
          simp only [hs, Option.any_some] at localTest
          cases prior : w.tokenFact child fact.token with
          | none => simp [prior] at localTest
          | some earlier =>
            simp only [prior, Option.any_some, decide_eq_true_eq] at localTest
            exact .nonterminal mem slotMem (ih earlier.rank (rank ▸ localTest) prior rfl)
        | terminal terminal =>
          exact .terminal mem slotMem (by simpa [hs, List.contains_iff_mem] using localTest)
        | multiTerminal members =>
          exact .terminal mem slotMem (by simpa [hs, List.contains_iff_mem] using localTest)

private theorem token_complete {g : Grammar} {w : Witness}
    (rules : checkRules g w 0 g.rules.size = true)
    (nullable : ∀ name, w.nullable name = true ↔ Nullable g name)
    {name token : String} (derives : Derives g name token) : w.first name token = true := by
  induction derives with
  | @terminal p slot token mem eligible has =>
    have check := checkedAt rules (by simpa using mem)
    have atSlot := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 _
      ((prefix_exact nullable).mpr eligible)
    cases slot with
    | nonterminal _ => simp [Slot.terminals] at has
    | terminal _ => exact List.all_eq_true.mp atSlot _ has
    | multiTerminal _ => exact List.all_eq_true.mp atSlot _ has
  | nonterminal mem eligible _ ih =>
    have check := checkedAt rules (by simpa using mem)
    have atSlot := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 _
      ((prefix_exact nullable).mpr eligible)
    obtain ⟨fact, found⟩ := Option.isSome_iff_exists.mp ih
    obtain ⟨member, rfl⟩ := token_found found
    exact List.all_eq_true.mp atSlot fact member

public theorem exact_of_checks {g : Grammar} {w : Witness}
    (entries : checkEntries g w 0 w.entries.size = true)
    (rules : checkRules g w 0 g.rules.size = true) : Exact g w := by
  have nullable := nullable_exact entries rules
  refine ⟨nullable, fun name token => ⟨?_, token_complete rules nullable⟩⟩
  intro found
  obtain ⟨_, fact⟩ := Option.isSome_iff_exists.mp found
  exact token_sound entries nullable fact

public theorem nullableSuffix_exact {g : Grammar} {w : Witness} (exact : Exact g w)
    (rhs : List Slot) : nullableSuffix w rhs = true ↔ NullableSuffix g rhs := by
  simp only [nullableSuffix, NullableSuffix, List.all_eq_true]
  constructor
  · intro h slot mem
    have hit := h slot mem
    cases slot with
    | nonterminal name => exact ⟨name, rfl, (exact.nullable name).mp hit⟩
    | terminal _ => cases hit
    | multiTerminal _ => cases hit
  · intro h slot mem
    obtain ⟨name, rfl, child⟩ := h slot mem
    exact (exact.nullable name).mpr child

public theorem firstSuffix_exact {g : Grammar} {w : Witness} (exact : Exact g w)
    (rhs : List Slot) (token : String) : firstSuffix w rhs token = true ↔ DerivesSuffix g rhs token := by
  simp only [firstSuffix, DerivesSuffix, List.any_eq_true, prefix_exact exact.nullable]
  refine exists_congr (fun slot => and_congr_right (fun _ => ?_))
  cases slot <;> simp [Slot.terminals, exact.first]

public theorem checkEntries_append {g : Grammar} {w : Witness} {start left right : Nat}
    (first : checkEntries g w start left = true)
    (last : checkEntries g w (start + left) right = true) :
    checkEntries g w start (left + right) = true := by
  unfold checkEntries at *
  rw [← List.range'_append_1, List.all_append, first, last]
  rfl

public theorem checkRules_append {g : Grammar} {w : Witness} {start left right : Nat}
    (first : checkRules g w start left = true)
    (last : checkRules g w (start + left) right = true) :
    checkRules g w start (left + right) = true := by
  unfold checkRules at *
  rw [← List.range'_append_1, List.all_append, first, last]
  rfl

end Silmaril.Proofs.Formats.Lemon.Construction.First
