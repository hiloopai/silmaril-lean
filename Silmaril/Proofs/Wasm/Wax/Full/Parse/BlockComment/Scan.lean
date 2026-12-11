module

public import Silmaril.Wasm.Wax.Full.Parse.BlockComment.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse.BlockComment

variable {src : LexSource} {i d j : Nat} {part tail : List Char}

private theorem read {c : Char} (h : src.chars.toList.drop i = c :: tail) :
    ∃ hi : i < src.chars.size, src.chars[i] = c ∧
      src.chars[i+1]? = tail.head? ∧ src.chars.toList.drop (i+1) = tail := by
  have len := congrArg List.length h
  simp at len
  have hi : i < src.chars.size := by omega
  have next : src.chars.toList.drop (i+1) = tail := by rw [← List.drop_drop, h]; rfl
  refine ⟨hi, ?_, by rw [← next, List.head?_drop, Array.getElem?_toList], next⟩
  simpa [hi] using congrArg List.head? h

public theorem scan (start : Nat) (g : Closes d part)
    (h : src.chars.toList.drop i = part ++ tail) :
    Lex.comment src start i (d+1) = .ok (i + part.length) := by
  induction g generalizing i with
  | last =>
    obtain ⟨hi,hc,hn,_⟩ := read h
    rw [Lex.comment]
    simp [hi, hc, hn]
  | push _ ih | pop _ ih =>
    obtain ⟨hi,hc,hn,ht⟩ := read h
    rw [Lex.comment]
    obtain ⟨_,_,_,rest⟩ := read ht
    simp [hi, hc, hn, ih rest, Nat.add_comm, Nat.add_left_comm]
  | @scalar d c rest nc no g ih =>
    obtain ⟨hi,hc,hn,ht⟩ := read h
    have head : (rest ++ tail).head? = rest.head? := by cases g <;> rfl
    change src.chars[i+1]? = (rest ++ tail).head? at hn
    rw [head] at hn
    rw [Lex.comment]
    simp [hi, hc, hn, not_and.mpr nc, not_and.mpr no, ih ht, Nat.add_comm, Nat.add_left_comm]

private theorem classify (start : Nat) {i : Nat} (hi : i ≤ src.chars.size) (d : Nat) :
    (∃ part tail, Closes d part ∧ src.chars.toList.drop i = part ++ tail) ∨
    Lex.comment src start i (d+1) =
      src.err src.chars.size src.chars.size "Malformed comment." := by
  cases h : src.chars.toList.drop i with
  | nil =>
    have len := congrArg List.length h
    simp at len
    have : i = src.chars.size := by omega
    right
    rw [Lex.comment]
    simp [this]
  | cons c rest =>
    obtain ⟨lt,hc,hn,ht⟩ := read h
    by_cases close : c = '*' ∧ rest.head? = some '/'
    · obtain ⟨rfl,hr⟩ := close
      obtain ⟨rs,rfl⟩ := List.head?_eq_some_iff.mp hr
      obtain ⟨lt',_,_,hs⟩ := read ht
      cases d with
      | zero => exact .inl ⟨_,rs,.last,rfl⟩
      | succ d =>
        rcases classify start (i := i+2) (by omega) d with ⟨part,tail,g,eq⟩ | err
        · rw [hs] at eq
          exact .inl ⟨_,tail,.pop g,by simp [eq]⟩
        · right
          rw [Lex.comment]
          simp [lt, hc, hn, err]
    by_cases opener : c = '/' ∧ rest.head? = some '*'
    · obtain ⟨rfl,hr⟩ := opener
      obtain ⟨rs,rfl⟩ := List.head?_eq_some_iff.mp hr
      obtain ⟨lt',_,_,hs⟩ := read ht
      rcases classify start (i := i+2) (by omega) (d+1) with ⟨part,tail,g,eq⟩ | err
      · rw [hs] at eq
        exact .inl ⟨_,tail,.push g,by simp [eq]⟩
      · right
        rw [Lex.comment]
        simp [lt, hc, hn, err]
    rcases classify start (i := i+1) lt d with ⟨part,tail,g,eq⟩ | err
    · rw [ht] at eq
      have head : rest.head? = part.head? := by rw [eq]; cases g <;> rfl
      rw [head] at close opener
      exact .inl ⟨_,tail,.scalar (c := c) (fun e k => close ⟨e,k⟩)
        (fun e k => opener ⟨e,k⟩) g,by simp [eq]⟩
    · right
      rw [Lex.comment]
      simp [lt, hc, hn, close, opener, err]
termination_by src.chars.size - i
decreasing_by all_goals omega

public theorem scan_iff (start : Nat) (hi : i ≤ src.chars.size) :
    Lex.comment src start i (d+1) = .ok j ↔
      ∃ part tail, Closes d part ∧ src.chars.toList.drop i = part ++ tail ∧
        j = i + part.length := by
  constructor
  · intro ok
    rcases classify start hi d with ⟨part,tail,g,h⟩ | err
    · rw [scan start g h] at ok
      exact ⟨part,tail,g,h,(Except.ok.inj ok).symm⟩
    · rw [err] at ok
      cases ok
  · rintro ⟨part,tail,g,h,rfl⟩
    exact scan start g h

public theorem error_iff (start : Nat) (hi : i ≤ src.chars.size) :
    Lex.comment src start i (d+1) = src.err src.chars.size src.chars.size "Malformed comment." ↔
      ¬ ∃ part tail, Closes d part ∧ src.chars.toList.drop i = part ++ tail := by
  constructor
  · rintro err ⟨part,tail,g,h⟩
    rw [scan start g h] at err
    cases err
  · exact (classify start hi d).resolve_left

end Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment
