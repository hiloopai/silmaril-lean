module
public import Silmaril.Logic.Lem.NameRestriction.Rule

public section
namespace Silmaril.Logic.Lem.NameRestriction.Proofs

variable {cs : List Char} {is : Ranges} {g : CharClass}

private theorem items_sound (h : items? cs = some is) : ClassItems cs is := by
  induction cs using items?.induct generalizing is with
  | case1 => cases h; exact .nil
  | case2 a b tail ok ih =>
    rw [items?, ite_eq_left ok] at h <;> try assumption
    obtain ⟨rest, eq, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .interval ok.1 ok.2.1 ok.2.2 (ih eq)
  | case3 _ _ _ bad => rw [items?, ite_eq_right bad] at h; cases h
  | case4 a tail notRange ok ih =>
    rw [items?, ite_eq_left ok] at h <;> try assumption
    obtain ⟨rest, eq, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .single ok (ih eq)
  | case5 _ _ _ bad => rw [items?, ite_eq_right bad] at h <;> first | assumption | cases h

private theorem head_char {c tail} (h : ClassItems (c :: tail) is) : classChar c := by
  cases h <;> assumption

private theorem items_complete (h : ClassItems cs is) : items? cs = some is := by
  induction h with
  | nil => rfl
  | interval a b le h ih => rw [items?, ite_eq_left ⟨a,b,le⟩, ih]; rfl
  | @single c tail is ok h ih =>
    have notRange (b : Char) (t : List Char) : tail ≠ '-' :: b :: t := by
      intro eq
      subst tail
      exact Bool.noConfusion (head_char h)
    rw [items?, ite_eq_left ok, ih] <;> simp [notRange]

private theorem noClose (h : ClassItems cs is) : ∀ c ∈ cs, c != ']' := by
  have no {a : Char} (ha : classChar a) : a ≠ ']' := by
    intro eq; subst a; exact Bool.noConfusion ha
  induction h with
  | nil => simp
  | single a _ ih => simpa [no a] using ih
  | interval a b _ _ ih => simpa [no a, no b] using ih

private theorem end_iff {q a} : end? cs = some (q, a) ↔ cs = classEnd q a := by
  constructor
  · intro eq; unfold end? at eq; split at eq <;> cases eq <;> rfl
  · rintro rfl; cases q <;> cases a <;> rfl

private theorem body_sound {n} (h : classBody? n cs = some g) :
    ClassSyntax ((if n then ['^'] else []) ++ cs) g := by
  unfold classBody? at h
  cases hi : items? (cs.takeWhile (· != ']')) with
  | none => rw [hi] at h; cases h
  | some is =>
    by_cases empty : is = []
    · simp [hi, empty, guard] at h; cases h
    cases he : end? (cs.dropWhile (· != ']')) with
    | none => simp [hi, he] at h
    | some b =>
      obtain ⟨q, a⟩ := b
      simp [hi, he, empty, guard] at h
      subst g
      have spec := ClassSyntax.bracket n q a (items_sound hi) empty
      rw [← end_iff.mp he, List.append_assoc, List.takeWhile_append_dropWhile] at spec
      exact spec

private theorem body_complete (n q a) (h : ClassItems cs is) (ne : is ≠ []) :
    classBody? n (cs ++ classEnd q a) = some ⟨n,is,q,a⟩ := by
  unfold classBody?
  rw [List.takeWhile_append_of_pos (noClose h), List.dropWhile_append_of_pos (noClose h)]
  have endOK := end_iff.mpr (rfl : classEnd q a = classEnd q a)
  have rest : (classEnd q a).dropWhile (· != ']') = classEnd q a := rfl
  have init : (classEnd q a).takeWhile (· != ']') = [] := rfl
  simp [rest, init, items_complete h, ne, endOK, guard]

theorem class_iff : class? cs = some g ↔ ClassSyntax cs g := by
  constructor
  · intro h; unfold class? at h; split at h <;> exact body_sound h
  · rintro ⟨n,q,a,h,ne⟩
    cases n
    · rename_i cs is
      cases cs with
      | nil => cases h; contradiction
      | cons c tail =>
        have different : c ≠ '^' := by
          intro eq; subst c; exact Bool.noConfusion (head_char h)
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
        rw [class?]
        · exact body_complete false q a h ne
        · simp [different]
    · exact body_complete true q a h ne

theorem matches_iff (g : CharClass) (xs : List Char) :
    g.matches xs ↔ ∃ ys, ys <+: xs ∧ (g.anchored → ys = xs) ∧
      g.count.allows ys.length ∧ ∀ c ∈ ys, g.accepts c := by
  unfold CharClass.matches
  split
  · rename_i anchor
    rw [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun h => ⟨xs, ⟨[], List.append_nil _⟩, fun _ => rfl, h⟩,
      fun ⟨_, _, eq, h⟩ => (eq anchor) ▸ h⟩
  · rename_i un
    rw [Bool.or_eq_true]
    constructor
    · rintro (h|h)
      · exact ⟨[], ⟨xs,rfl⟩, fun a => (un a).elim, h, by simp⟩
      cases xs with
      | nil => cases h
      | cons c cs =>
        have one : g.count.allows 1 := by cases g.count <;> rfl
        exact ⟨[c], ⟨cs,rfl⟩, fun a => (un a).elim, one, by simpa using h⟩
    · rintro ⟨ys, ⟨_, rfl⟩, _, h, ok⟩
      cases ys with
      | nil => exact .inl h
      | cons c cs => exact .inr (ok c (.head _))

theorem fromClass_iff (name : String) (pre : List Char) (g : CharClass) :
    (Rule.fromClass pre g).Admits name ↔ pre <+: name.toList ∧ g.matches (name.toList.drop pre.length) := by
  unfold Rule.fromClass
  split
  · rename_i un
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at un
    simp [Rule.Admits, CharClass.matches, un.1, un.2]
  · rfl

end Silmaril.Logic.Lem.NameRestriction.Proofs
