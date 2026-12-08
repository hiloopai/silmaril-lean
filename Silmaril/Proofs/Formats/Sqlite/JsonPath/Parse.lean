module

public import Silmaril.Formats.Sqlite.JsonPath.Parse.Defs

public section

namespace Silmaril.Proofs.Formats.Sqlite.JsonPath.Parse

open Silmaril.Formats Silmaril.Formats.Sqlite.JsonPath Silmaril.Formats.Sqlite.JsonPath.Parse

universe u v

private theorem parseBracketStep_isArrayStep {pos : Nat} {cs : List Char} {step : Step}
    {pos' : Nat} {tail : List Char}
    (h : parseBracketStep pos cs = .ok (step, pos', tail)) :
    step.isArrayStep = true := by
  unfold parseBracketStep at h
  split at h
  · cases h
  · cases h
  · cases h; rfl
  · split at h
    · split at h <;> cases h; rfl
    · cases h
  · cases h
  · split at h
    · split at h <;> cases h; rfl
    · cases h

private theorem resolveStepBy_nonList_of_isArrayStep {Key : Type v} {Scalar : Type u} [BEq Key]
    (encodeKey : String → Key) (root : KeyedRawJson Key Scalar)
    (hnotList : ∀ elems, root ≠ .list elems) {step : Step} (harr : step.isArrayStep = true) :
    resolveStepBy encodeKey root step = none := by
  cases step with
  | bareLabel _ | quotedLabel _ => cases harr
  | index _ =>
    cases root with
    | list elems => exact (hnotList elems rfl).elim
    | scalar _ | map _ => rfl
  | fromEnd n =>
    cases n with
    | zero => rfl
    | succ _ =>
      cases root with
      | list elems => exact (hnotList elems rfl).elim
      | scalar _ | map _ => rfl
  | append => rfl

theorem resolveCharsLazyBy_eq_resolveBy_of_parseSteps {Key : Type v} {Scalar : Type u} [BEq Key]
    (encodeKey : String → Key) :
    ∀ (cs : List Char) (pos : Nat) (root : KeyedRawJson Key Scalar) (path : Path),
      parseSteps pos cs = .ok path →
      resolveCharsLazyBy encodeKey root pos cs = .ok (resolveBy encodeKey root path) := by
  intro cs
  induction hn : cs.length using Nat.strong_induction_on generalizing cs with
  | h len ih =>
    subst hn
    intro pos root path hp
    cases cs with
    | nil =>
      unfold parseSteps at hp
      cases hp
      rfl
    | cons c rest =>
      unfold parseSteps at hp
      unfold resolveCharsLazyBy
      split at hp
      · cases hp
      · rename_i rest'
        cases hdot : parseDotStep (pos + 1) rest' with
        | error e => simp [hdot] at hp
        | ok res =>
          rcases res with ⟨step, pos', tail⟩
          simp only [hdot] at hp
          cases htail : parseSteps pos' tail with
          | error e => simp [htail] at hp
          | ok steps =>
            simp only [htail, Except.ok.injEq] at hp
            subst hp
            simp only [hdot, resolveBy]
            cases hstep : resolveStepBy encodeKey root step with
            | none => rfl
            | some child =>
              have hlt : tail.length < rest'.length := parseDotStep_length_lt hdot
              exact ih tail.length (Nat.lt_trans hlt (Nat.lt_succ_self _)) tail rfl pos' child
                steps htail
      · rename_i rest'
        cases hbr : parseBracketStep (pos + 1) rest' with
        | error e => simp [hbr] at hp
        | ok res =>
          rcases res with ⟨step, pos', tail⟩
          simp only [hbr] at hp
          cases htail : parseSteps pos' tail with
          | error e => simp [htail] at hp
          | ok steps =>
            simp only [htail, Except.ok.injEq] at hp
            subst hp
            have harr := parseBracketStep_isArrayStep hbr
            cases root with
            | list elems =>
              simp only [hbr, resolveBy]
              cases hstep : resolveStepBy encodeKey (.list elems) step with
              | none => rfl
              | some child =>
                have hlt : tail.length < rest'.length := parseBracketStep_length_lt hbr
                exact ih tail.length (Nat.lt_trans hlt (Nat.lt_succ_self _)) tail rfl pos' child
                  steps htail
            | scalar s =>
              have hnone := resolveStepBy_nonList_of_isArrayStep encodeKey (.scalar s)
                (fun _ h => by cases h) harr
              simp [resolveBy, hnone]
            | map entries =>
              have hnone := resolveStepBy_nonList_of_isArrayStep encodeKey (.map entries)
                (fun _ h => by cases h) harr
              simp [resolveBy, hnone]
      · cases hp

theorem resolveTextLazyBy_eq_resolveBy_of_parsePath {Key : Type v} {Scalar : Type u} [BEq Key]
    (encodeKey : String → Key) (root : KeyedRawJson Key Scalar) {text : String} {path : Path}
    (h : parsePath text = .ok path) :
    resolveTextLazyBy encodeKey root text = .ok (resolveBy encodeKey root path) := by
  unfold parsePath at h
  unfold resolveTextLazyBy
  cases hlist : text.toList with
  | nil => simp [hlist] at h
  | cons c rest =>
    simp only [hlist] at h
    split at h
    · exact resolveCharsLazyBy_eq_resolveBy_of_parseSteps encodeKey rest 1 root path h
    · cases h

end Silmaril.Proofs.Formats.Sqlite.JsonPath.Parse
