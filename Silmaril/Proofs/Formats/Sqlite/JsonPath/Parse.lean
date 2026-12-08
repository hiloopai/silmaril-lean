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
  cases cs with
  | nil => simp [parseBracketStep] at h
  | cons c rest =>
    simp only [parseBracketStep] at h
    by_cases h0 : (c == '\x00') = true
    · simp [h0] at h
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hh : (c == '#') = true
      · simp only [hh, ↓reduceIte] at h
        cases rest with
        | nil => cases h
        | cons r after =>
          by_cases hr : (r == ']') = true
          · simp only [hr, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _, _⟩; rfl
          · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hm : (r == '-') = true
            · simp only [hm, ↓reduceIte] at h
              cases after with
              | nil => cases h
              | cons d after2 =>
                by_cases hd : isAsciiDigit d = true
                · simp only [hd, ↓reduceIte] at h
                  cases hdig : parseDigitsAux (pos + 3) (d.toNat - '0'.toNat) after2 with
                  | mk n r1 =>
                    cases r1 with
                    | mk pos1 tail1 =>
                      simp only [hdig] at h
                      cases tail1 with
                      | nil => cases h
                      | cons close after3 =>
                        by_cases hcl : (close == ']') = true
                        · simp only [hcl, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, _, _⟩; rfl
                        · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h
                          by_cases hcn : (close == '\x00') = true <;> simp [hcn] at h
                · simp [hd] at h
            · simp [hm] at h
      · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hd : isAsciiDigit c = true
        · simp only [hd, ↓reduceIte] at h
          cases hdig : parseDigitsAux (pos + 1) (c.toNat - '0'.toNat) rest with
          | mk n r1 =>
            cases r1 with
            | mk pos1 tail1 =>
              simp only [hdig] at h
              cases tail1 with
              | nil => cases h
              | cons close after =>
                by_cases hcl : (close == ']') = true
                · simp only [hcl, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _, _⟩; rfl
                · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hcn : (close == '\x00') = true <;> simp [hcn] at h
        · simp [hd] at h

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

theorem resolveCharsLazyAux_eq_resolveBy_of_parseStepsAux {Key : Type v} {Scalar : Type u}
    [BEq Key] (encodeKey : String → Key) :
    ∀ (fuel : Nat) (pos : Nat) (cs : List Char) (root : KeyedRawJson Key Scalar) (path : Path),
      parseStepsAux fuel pos cs = .ok path →
      resolveCharsLazyAux encodeKey fuel root pos cs = .ok (resolveBy encodeKey root path)
  | 0, _, _, _, _, hp => by simp [parseStepsAux] at hp
  | fuel + 1, pos, cs, root, path, hp => by
    cases cs with
    | nil =>
      simp only [parseStepsAux, Except.ok.injEq] at hp
      subst hp
      rfl
    | cons c rest =>
      simp only [parseStepsAux] at hp
      simp only [resolveCharsLazyAux]
      by_cases h0 : (c == '\x00') = true
      · simp [h0] at hp
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        by_cases hdotc : (c == '.') = true
        · simp only [hdotc, ↓reduceIte] at hp ⊢
          cases hdot : parseDotStep (pos + 1) rest with
          | error e => simp [hdot] at hp
          | ok res =>
            rcases res with ⟨step, pos', tail⟩
            simp only [hdot] at hp ⊢
            cases htail : parseStepsAux fuel pos' tail with
            | error e => simp [htail] at hp
            | ok steps =>
              simp only [htail, Except.ok.injEq] at hp
              subst hp
              simp only [resolveBy]
              cases hstep : resolveStepBy encodeKey root step with
              | none => rfl
              | some child =>
                exact resolveCharsLazyAux_eq_resolveBy_of_parseStepsAux
                  encodeKey fuel pos' tail child steps htail
        · simp only [hdotc, Bool.false_eq_true, ↓reduceIte] at hp ⊢
          by_cases hbrc : (c == '[') = true
          · simp only [hbrc, ↓reduceIte] at hp ⊢
            cases hbr : parseBracketStep (pos + 1) rest with
            | error e => simp [hbr] at hp
            | ok res =>
              rcases res with ⟨step, pos', tail⟩
              simp only [hbr] at hp
              cases htail : parseStepsAux fuel pos' tail with
              | error e => simp [htail] at hp
              | ok steps =>
                simp only [htail, Except.ok.injEq] at hp
                subst hp
                have harr := parseBracketStep_isArrayStep hbr
                cases root with
                | list elems =>
                  simp only [resolveBy]
                  cases hstep : resolveStepBy encodeKey (.list elems) step with
                  | none => rfl
                  | some child =>
                    exact resolveCharsLazyAux_eq_resolveBy_of_parseStepsAux
                      encodeKey fuel pos' tail child steps htail
                | scalar s =>
                  have hnone := resolveStepBy_nonList_of_isArrayStep encodeKey (.scalar s)
                    (fun _ h => by cases h) harr
                  simp [resolveBy, hnone]
                | map entries =>
                  have hnone := resolveStepBy_nonList_of_isArrayStep encodeKey (.map entries)
                    (fun _ h => by cases h) harr
                  simp [resolveBy, hnone]
          · simp [hbrc] at hp

theorem resolveTextLazyBy_eq_resolveBy_of_parsePath {Key : Type v} {Scalar : Type u} [BEq Key]
    (encodeKey : String → Key) (root : KeyedRawJson Key Scalar) {text : String} {path : Path}
    (h : parsePath text = .ok path) :
    resolveTextLazyBy encodeKey root text = .ok (resolveBy encodeKey root path) := by
  unfold parsePath at h
  unfold resolveTextLazyBy
  cases hlist : text.toList with
  | nil => simp [hlist] at h
  | cons c rest =>
    simp only [hlist] at h ⊢
    by_cases hd : (c == '$') = true
    · simp only [hd, ↓reduceIte] at h ⊢
      exact resolveCharsLazyAux_eq_resolveBy_of_parseStepsAux
        encodeKey (rest.length + 1) 1 rest root path h
    · simp [hd] at h

end Silmaril.Proofs.Formats.Sqlite.JsonPath.Parse
