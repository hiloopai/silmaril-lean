module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Strings.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Sequences.Thms

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.StringProofs

universe u

theorem firstOutsideFrom_eq_none {r : Repertoire} {i : Nat} {cs : List Char} :
    r.firstOutsideFrom i cs = none ↔ ∀ c ∈ cs, c ∈ r := by
  induction cs generalizing i with
  | nil => simp [Repertoire.firstOutsideFrom]
  | cons c cs ih =>
    by_cases h : c ∈ r <;> simp [Repertoire.firstOutsideFrom, h, ih]

theorem firstOutsideFrom_eq_some {r : Repertoire} {i j : Nat} {c : Char} {cs : List Char}
    (h : r.firstOutsideFrom i cs = some (j, c)) : i ≤ j ∧ cs[j - i]? = some c ∧ c ∉ r := by
  induction cs generalizing i with
  | nil => simp [Repertoire.firstOutsideFrom] at h
  | cons d cs ih =>
    by_cases hd : d ∈ r
    · simp only [Repertoire.firstOutsideFrom, List.contains_iff_mem, hd, ite_true] at h
      obtain ⟨hij, hget, hc⟩ := ih h
      refine ⟨by omega, ?_, hc⟩
      obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - (i + 1), by omega⟩
      simpa [show i + 1 + k - i = k + 1 by omega] using hget
    · simp only [Repertoire.firstOutsideFrom, List.contains_iff_mem, hd, ite_false,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hd]

theorem mem_characters {r : Repertoire} {v : Value.{u}} :
    (SetData.characters r).mem v ↔ ∃ c ∈ r, Value.character c = v := by
  simp [SetData.characters, eq_comm]

theorem lift_characters {r : Repertoire} {xs : List Value.{u}}
    (h : ∀ x ∈ xs, ∃ c ∈ r, Value.character c = x) :
    ∃ cs : List Char, cs.map Value.character = xs ∧ ∀ c ∈ cs, c ∈ r := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨c, hc, rfl⟩ := h x (by simp)
    obtain ⟨cs, rfl, hcs⟩ := ih fun y hy => h y (by simp [hy])
    exact ⟨c :: cs, rfl, fun d hd => (List.mem_cons.mp hd).elim (· ▸ hc) (hcs d)⟩

theorem mem_strings {r : Repertoire} {v : Value.{u}} :
    (SetData.strings r).mem v ↔ ∃ s : String, Value.string s = v ∧ ∀ c ∈ s.toList, c ∈ r := by
  rw [SetData.strings, SetData.mem_sequences_iff_tuple]
  constructor
  · rintro ⟨xs, rfl, hxs⟩
    obtain ⟨cs, rfl, hcs⟩ := lift_characters fun x hx => mem_characters.mp (hxs x hx)
    exact ⟨String.ofList cs, by simp [Value.string], by simpa using hcs⟩
  · rintro ⟨s, rfl, hs⟩
    refine ⟨s.toList.map Value.character, rfl, ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    exact mem_characters.mpr ⟨c, hs c hc, rfl⟩

theorem string_eq_tuple_iff {s : String} {xs : List Value.{u}} :
    Value.string s = Value.tuple xs ↔ s.toList.map Value.character = xs :=
  Value.tuple_injective.eq_iff

theorem character_ne_integer (c : Char) (n : Int) : Value.character.{u} c ≠ Value.integer n :=
  fun h => Kind.noConfusion (Value.tagged_inj.mp h).1

theorem string_eq_integer_tuple_iff {s : String} {ns : List Int} :
    Value.string.{u} s = Value.tuple (ns.map Value.integer) ↔ s = "" ∧ ns = [] := by
  rw [string_eq_tuple_iff]
  constructor
  · intro h
    match hs : s.toList, ns with
    | [], [] => exact ⟨String.toList_eq_nil_iff.mp hs, rfl⟩
    | [], _ :: _ => simp [hs] at h
    | _ :: _, [] => simp [hs] at h
    | c :: _, n :: _ =>
      simp only [hs, List.map_cons, List.cons.injEq] at h
      exact absurd h.1 (character_ne_integer c n)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- In-domain `SubSeq` of a decoded string is the decoded substring. -/
theorem subSeq_string (policy : Unspecified.{u}) (s : String) {m n : Int} (lo : 1 ≤ m)
    (hi : n ≤ s.length) (ordered : m ≤ n + 1) :
    Value.subSeq policy (Value.string s) m n =
      Value.string (String.ofList ((s.toList.drop (m - 1).toNat).take (n + 1 - m).toNat)) := by
  rw [Value.string, Value.subSeq_tuple policy _ lo (by rw [List.length_map, String.length_toList]; exact hi)
    ordered]
  simp [Value.string, List.map_drop, List.map_take]

theorem concatBody_string (policy : Unspecified.{u}) (s t : String) :
    Value.concatBody policy (Value.string s) (Value.string t) s.length t.length =
      Value.string (s ++ t) := by
  have := Value.concatBody_tuple policy (s.toList.map Value.character) (t.toList.map Value.character)
  simpa [Value.string, String.toList_append, String.length_toList] using this

theorem tuple_integer_not_mem_strings {r : Repertoire} (xs ys : List Value.{u}) (n : Int) :
    ¬ (SetData.strings r).mem (Value.tuple (xs ++ Value.integer n :: ys)) := by
  rw [mem_strings]
  rintro ⟨s, h, -⟩
  have hn : Value.integer n ∈ s.toList.map Value.character := by
    rw [string_eq_tuple_iff.mp h]; simp
  obtain ⟨c, -, hc⟩ := List.mem_map.mp hn
  exact character_ne_integer c n hc

end Silmaril.Logic.Temporal.TLA.Data.Tagged.StringProofs
