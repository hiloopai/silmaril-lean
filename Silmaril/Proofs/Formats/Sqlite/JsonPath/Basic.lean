module

public import Silmaril.Formats.Sqlite.JsonPath.Defs
public import Silmaril.Formats.Json.RawPath.Thms
public import Silmaril.Formats.Json.Ordered

public section

namespace Silmaril.Proofs.Formats.Sqlite.JsonPath

open Silmaril.Formats Silmaril.Formats.Sqlite.JsonPath

universe u v

section Resolve

variable {Key : Type v} {Scalar : Type u} [BEq Key]

theorem resolveStepBy_fromEnd_eq_some_iff (encodeKey : String → Key)
    (items : RawSyn Key Scalar .arr) (n : Nat) (target : KeyedRawJson Key Scalar) :
    resolveStepBy encodeKey (.list items) (.fromEnd (n + 1)) = some target ↔
      ∃ i : Nat, i + (n + 1) = items.toList.length ∧ items.toList[i]? = some target := by
  simp only [resolveStepBy]
  split
  · rename_i h
    constructor
    · exact fun found => ⟨items.toList.length - (n + 1), Nat.sub_add_cancel h, found⟩
    · rintro ⟨i, hi, found⟩
      have hi' : items.toList.length - (n + 1) = i := by omega
      simpa only [hi'] using found
  · rename_i h
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨i, hi, _⟩
      exact (h (by omega)).elim

theorem resolveBy_ofJsonPath_eq_get? (encodeKey : String → Key)
    (root : KeyedRawJson Key Scalar) (path : JsonPath) :
    resolveBy encodeKey root (Path.ofJsonPath path) =
      root.get? (path.map (RawJsonPath.mapStep encodeKey)) := by
  induction path generalizing root with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | index i =>
      cases root with
      | list elems =>
        simp only [Path.ofJsonPath, List.map_cons, Step.ofJsonStep, resolveBy, resolveStepBy,
          RawJsonPath.mapStep, RawSyn.get?]
        cases h : elems.toList[i]? with
        | none => rfl
        | some child => exact ih child
      | scalar _ | map _ => rfl
    | key name =>
      cases root with
      | map entries =>
        simp only [Path.ofJsonPath, List.map_cons, Step.ofJsonStep, resolveBy, resolveStepBy,
          RawJsonPath.mapStep, RawSyn.get?]
        cases h : entries.toEntries.find? (fun e => e.1 == encodeKey name) with
        | none => rfl
        | some entry => exact ih entry.2
      | scalar _ | list _ => rfl

theorem resolve_ofJsonPath_eq_get? (root : RawJson Scalar) (path : JsonPath) :
    resolve root (Path.ofJsonPath path) = root.get? path := by
  have hmap : path.map (RawJsonPath.mapStep (id : String → String)) = path := by
    induction path with
    | nil => rfl
    | cons s rs ih =>
      cases s <;> simp [RawJsonPath.mapStep, ih]
  rw [resolve, resolveBy_ofJsonPath_eq_get?, hmap]

theorem resolve_ofJsonPath_eq_rawJsonPath_of_wellFormed
    {root : RawJson Scalar} (h : root.WellFormed) (path : JsonPath) :
    RawJsonPath.resolve root path = .ok (resolve root (Path.ofJsonPath path)) := by
  rw [resolve_ofJsonPath_eq_get?, RawJsonPath.resolve_eq_ok_get?_of_wellFormed h]

end Resolve

section Update

variable {Key : Type v} {Scalar : Type u} [BEq Key]

private theorem editObjEntries_find_some (target : Key)
    (f : KeyedRawJson Key Scalar → _) (removeLeaf : Bool) :
    ∀ (items : List (Key × KeyedRawJson Key Scalar)) (found : Key × KeyedRawJson Key Scalar),
      items.find? (fun e => e.1 == target) = some found →
      ∃ res, editObjEntries target f removeLeaf items = some res
  | [], _, h => by simp at h
  | (k, v) :: rest, found, h => by
    simp only [List.find?] at h
    simp only [editObjEntries]
    split
    · rename_i hk
      cases removeLeaf
      · cases f v <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · rename_i hk
      simp only [hk] at h
      obtain ⟨res, hres⟩ := editObjEntries_find_some target f removeLeaf rest found h
      rw [hres]
      cases res <;> exact ⟨_, rfl⟩

private theorem editObjEntries_find_none (target : Key)
    (f : KeyedRawJson Key Scalar → _) (removeLeaf : Bool) :
    ∀ items : List (Key × KeyedRawJson Key Scalar),
      items.find? (fun e => e.1 == target) = none →
      editObjEntries target f removeLeaf items = none
  | [], _ => rfl
  | (k, v) :: rest, h => by
    simp only [List.find?] at h
    cases hk : (k == target)
    · simp only [hk] at h
      simp only [editObjEntries, hk, Bool.false_eq_true, ↓reduceIte,
        editObjEntries_find_none target f removeLeaf rest h]
    · simp [hk] at h

private theorem editObjEntries_find_some_eq (target : Key)
    (f g : KeyedRawJson Key Scalar → _) (removeLeaf : Bool) :
    ∀ (items : List (Key × KeyedRawJson Key Scalar)) (found : Key × KeyedRawJson Key Scalar),
      items.find? (fun e => e.1 == target) = some found →
      f found.2 = g found.2 →
      editObjEntries target f removeLeaf items = editObjEntries target g removeLeaf items
  | [], _, h, _ => by simp at h
  | (k, v) :: rest, found, h, hfg => by
    simp only [List.find?] at h
    cases hk : (k == target)
    · simp only [hk] at h
      simp only [editObjEntries, hk, Bool.false_eq_true, ↓reduceIte,
        editObjEntries_find_some_eq target f g removeLeaf rest found h hfg]
    · simp only [hk, Option.some.injEq] at h
      subst h
      simp only [editObjEntries, hk, ↓reduceIte]
      cases removeLeaf <;> simp [hfg]

private theorem editArrList_at_eq (f g : KeyedRawJson Key Scalar → _)
    (removeLeaf : Bool) (ins : Option (KeyedRawJson Key Scalar)) :
    ∀ (idx : Nat) (items : List (KeyedRawJson Key Scalar)) (elem : KeyedRawJson Key Scalar),
      items[idx]? = some elem →
      f elem = g elem →
      editArrList idx f removeLeaf ins items = editArrList idx g removeLeaf ins items
  | _, [], _, h, _ => by simp at h
  | 0, head :: tail, elem, h, hfg => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [editArrList]
    cases removeLeaf <;> cases ins <;> simp [hfg]
  | n + 1, head :: tail, elem, h, hfg => by
    simp only [List.getElem?_cons_succ] at h
    simp only [editArrList, editArrList_at_eq f g removeLeaf ins n tail elem h hfg]

private theorem editArrList_at_unchanged (f : KeyedRawJson Key Scalar → _) :
    ∀ (idx : Nat) (items : List (KeyedRawJson Key Scalar)) (elem : KeyedRawJson Key Scalar),
      items[idx]? = some elem →
      (f elem = .updated elem ∨ f elem = .notFound) →
      editArrList idx f false none items = .ok items
  | _, [], _, h, _ => by simp at h
  | 0, head :: tail, elem, h, hunch => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [editArrList, Bool.false_eq_true, ↓reduceIte]
    rcases hunch with h1 | h1 <;> simp [h1]
  | n + 1, head :: tail, elem, h, hunch => by
    simp only [List.getElem?_cons_succ] at h
    simp only [editArrList, editArrList_at_unchanged f n tail elem h hunch]

private theorem editObjEntries_at_unchanged (target : Key)
    (f : KeyedRawJson Key Scalar → _) :
    ∀ (items : List (Key × KeyedRawJson Key Scalar)) (found : Key × KeyedRawJson Key Scalar),
      items.find? (fun e => e.1 == target) = some found →
      (f found.2 = .updated found.2 ∨ f found.2 = .notFound) →
      editObjEntries target f false items = some (.ok items)
  | [], _, h, _ => by simp at h
  | (k, v) :: rest, found, h, hunch => by
    simp only [List.find?] at h
    cases hk : (k == target)
    · simp only [hk] at h
      simp only [editObjEntries, hk, Bool.false_eq_true, ↓reduceIte,
        editObjEntries_at_unchanged target f rest found h hunch]
    · simp only [hk, Option.some.injEq] at h
      subst h
      simp only [editObjEntries, hk, ↓reduceIte, Bool.false_eq_true]
      rcases hunch with h1 | h1 <;> simp [h1]

private theorem editNonRootBy_insert_existing (encodeKey : String → Key)
    (val : KeyedRawJson Key Scalar) (prevIsArray : Bool) :
    ∀ (path : Path) (node : KeyedRawJson Key Scalar),
      (resolveBy encodeKey node path).isSome →
      editNonRootBy encodeKey .insert (some val) prevIsArray node path = .updated node ∨
      editNonRootBy encodeKey .insert (some val) prevIsArray node path = .notFound
  | [], node, _ => Or.inl rfl
  | step :: rest, node, hres => by
    simp only [resolveBy] at hres
    cases hstep : resolveStepBy encodeKey node step with
    | none => simp [hstep] at hres
    | some child =>
      rw [hstep] at hres
      have ih := editNonRootBy_insert_existing encodeKey val
      cases step with
      | bareLabel name | quotedLabel name =>
        cases node with
        | map entries =>
          simp only [resolveStepBy] at hstep
          cases hfind : entries.toEntries.find? (fun e => e.1 == encodeKey name) with
          | none => simp [hfind] at hstep
          | some found =>
            simp only [hfind, Option.map_some, Option.some.injEq] at hstep
            subst hstep
            have hchild := ih false rest found.2 hres
            have hed := editObjEntries_at_unchanged (encodeKey name)
              (fun c => editNonRootBy encodeKey .insert (some val) false c rest)
              entries.toEntries found hfind hchild
            left
            simp only [editNonRootBy, Bool.false_and, hed, KeyedRawJson.mapOf,
              RawSyn.ofEntries_toEntries]
        | scalar _ | list _ => simp [resolveStepBy] at hstep
      | index i =>
        cases node with
        | list elems =>
          simp only [resolveStepBy] at hstep
          have hlt : i < elems.toList.length := by
            by_contra hge
            have : elems.toList[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
            rw [this] at hstep; cases hstep
          have hle : i ≤ elems.toList.length := Nat.le_of_lt hlt
          have hchild := ih true rest child hres
          have hed := editArrList_at_unchanged
            (fun c => editNonRootBy encodeKey .insert (some val) true c rest)
            i elems.toList child hstep hchild
          left
          simp only [editNonRootBy, resolveArrayEditIndex, hle, ↓reduceIte, hlt,
            Bool.false_and, hed, KeyedRawJson.listOf, RawSyn.ofList_toList]
        | scalar _ | map _ => simp [resolveStepBy] at hstep
      | fromEnd n =>
        cases n with
        | zero => simp [resolveStepBy] at hstep
        | succ k =>
          cases node with
          | list elems =>
            simp only [resolveStepBy] at hstep
            split at hstep
            · rename_i hle
              have hlt : elems.toList.length - (k + 1) < elems.toList.length := by omega
              have hchild := ih true rest child hres
              have hed := editArrList_at_unchanged
                (fun c => editNonRootBy encodeKey .insert (some val) true c rest)
                (elems.toList.length - (k + 1)) elems.toList child hstep hchild
              left
              simp only [editNonRootBy, resolveArrayEditIndex, hle, ↓reduceIte, hlt,
                Bool.false_and, hed, KeyedRawJson.listOf, RawSyn.ofList_toList]
            · cases hstep
          | scalar _ | map _ => simp [resolveStepBy] at hstep
      | append => simp [resolveStepBy] at hstep

theorem jsonInsert_eq_self_of_resolve_some {root : RawJson Scalar} {path : Path}
    {target : RawJson Scalar} (h : resolve root path = some target) (val : RawJson Scalar) :
    jsonInsert root path val = root := by
  cases path with
  | nil => rfl
  | cons step rest =>
    have hsome : (resolveBy id root (step :: rest)).isSome := by simp [resolve] at h; simp [h]
    rcases editNonRootBy_insert_existing id val false (step :: rest) root hsome with hed | hed <;>
      simp [jsonInsert, update, updateBy, hed]

private theorem editNonRootBy_noCreate_missing (encodeKey : String → Key)
    (mode : EditMode) (hnc : mode.createsMissing = false)
    (val : Option (KeyedRawJson Key Scalar)) (prevIsArray : Bool) :
    ∀ (path : Path) (node : KeyedRawJson Key Scalar),
      resolveBy encodeKey node path = none →
      editNonRootBy encodeKey mode val prevIsArray node path = .updated node ∨
      editNonRootBy encodeKey mode val prevIsArray node path = .notFound
  | [], node, h => by simp [resolveBy] at h
  | step :: rest, node, hres => by
    simp only [resolveBy] at hres
    cases hstep : resolveStepBy encodeKey node step with
    | none =>
      cases step with
      | bareLabel name | quotedLabel name =>
        cases node with
        | map entries =>
          simp only [resolveStepBy] at hstep
          cases hfind : entries.toEntries.find? (fun e => e.1 == encodeKey name) with
          | none =>
            have hed := editObjEntries_find_none (encodeKey name)
              (fun c => editNonRootBy encodeKey mode val false c rest)
              (mode == .remove && rest.isEmpty) entries.toEntries hfind
            right
            simp only [editNonRootBy, hed, hnc, Bool.false_eq_true, ↓reduceIte]
          | some _ => simp [hfind] at hstep
        | scalar _ | list _ => right; rfl
      | index i =>
        cases node with
        | list elems =>
          simp only [resolveStepBy] at hstep
          have hge : elems.toList.length ≤ i := by
            by_contra hlt
            have hlt' : i < elems.toList.length := Nat.lt_of_not_le hlt
            simp [List.getElem?_eq_getElem hlt'] at hstep
          right
          simp only [editNonRootBy, resolveArrayEditIndex]
          split
          · rename_i hle
            have hnotlt : ¬ i < elems.toList.length := by omega
            simp [hnotlt, hnc]
          · rfl
        | scalar _ | map _ => right; rfl
      | fromEnd n =>
        cases node with
        | list elems =>
          cases n with
          | zero =>
            right
            simp only [editNonRootBy, resolveArrayEditIndex, Nat.zero_le, ↓reduceIte,
              Nat.sub_zero, Nat.lt_irrefl, hnc, Bool.false_eq_true]
          | succ k =>
            simp only [resolveStepBy] at hstep
            split at hstep
            · rename_i hle
              have hlt : elems.toList.length - (k + 1) < elems.toList.length := by omega
              simp [List.getElem?_eq_getElem hlt] at hstep
            · rename_i hgt
              right
              simp only [editNonRootBy, resolveArrayEditIndex, hgt, ↓reduceIte]
        | scalar _ | map _ => right; rfl
      | append =>
        cases node with
        | list elems =>
          right
          simp only [editNonRootBy, resolveArrayEditIndex, Nat.lt_irrefl, ↓reduceIte,
            hnc, Bool.false_eq_true]
        | scalar _ | map _ => right; rfl
    | some child =>
      rw [hstep] at hres
      have hrest : rest ≠ [] := by
        intro hnil; subst hnil; simp [resolveBy] at hres
      have hrestEmpty : rest.isEmpty = false := by
        cases rest with
        | nil => exact (hrest rfl).elim
        | cons _ _ => rfl
      have hrem : (mode == .remove && rest.isEmpty) = false := by simp [hrestEmpty]
      have hains : (mode == .arrayInsert && rest.isEmpty) = false := by simp [hrestEmpty]
      have ih := editNonRootBy_noCreate_missing encodeKey mode hnc val
      cases step with
      | bareLabel name | quotedLabel name =>
        cases node with
        | map entries =>
          simp only [resolveStepBy] at hstep
          cases hfind : entries.toEntries.find? (fun e => e.1 == encodeKey name) with
          | none => simp [hfind] at hstep
          | some found =>
            simp only [hfind, Option.map_some, Option.some.injEq] at hstep
            subst hstep
            have hchild := ih false rest found.2 hres
            have hed := editObjEntries_at_unchanged (encodeKey name)
              (fun c => editNonRootBy encodeKey mode val false c rest)
              entries.toEntries found hfind hchild
            left
            simp only [editNonRootBy, hrem, hed, KeyedRawJson.mapOf, RawSyn.ofEntries_toEntries]
        | scalar _ | list _ => simp [resolveStepBy] at hstep
      | index i =>
        cases node with
        | list elems =>
          simp only [resolveStepBy] at hstep
          have hlt : i < elems.toList.length := by
            by_contra hge
            have : elems.toList[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
            rw [this] at hstep; cases hstep
          have hle : i ≤ elems.toList.length := Nat.le_of_lt hlt
          have hchild := ih true rest child hres
          have hed := editArrList_at_unchanged
            (fun c => editNonRootBy encodeKey mode val true c rest)
            i elems.toList child hstep hchild
          left
          simp only [editNonRootBy, resolveArrayEditIndex, hle, ↓reduceIte, hlt,
            hrem, hains, Bool.false_eq_true, hed, KeyedRawJson.listOf, RawSyn.ofList_toList]
        | scalar _ | map _ => simp [resolveStepBy] at hstep
      | fromEnd n =>
        cases n with
        | zero => simp [resolveStepBy] at hstep
        | succ k =>
          cases node with
          | list elems =>
            simp only [resolveStepBy] at hstep
            split at hstep
            · rename_i hle
              have hlt : elems.toList.length - (k + 1) < elems.toList.length := by omega
              have hchild := ih true rest child hres
              have hed := editArrList_at_unchanged
                (fun c => editNonRootBy encodeKey mode val true c rest)
                (elems.toList.length - (k + 1)) elems.toList child hstep hchild
              left
              simp only [editNonRootBy, resolveArrayEditIndex, hle, ↓reduceIte, hlt,
                hrem, hains, Bool.false_eq_true, hed, KeyedRawJson.listOf, RawSyn.ofList_toList]
            · cases hstep
          | scalar _ | map _ => simp [resolveStepBy] at hstep
      | append => simp [resolveStepBy] at hstep

theorem jsonReplace_eq_self_of_resolve_none {root : RawJson Scalar} {path : Path}
    (h : resolve root path = none) (val : RawJson Scalar) :
    jsonReplace root path val = root := by
  cases path with
  | nil => simp [resolve, resolveBy] at h
  | cons step rest =>
    rcases editNonRootBy_noCreate_missing id .replace rfl (some val) false (step :: rest) root h
      with hed | hed <;> simp [jsonReplace, update, updateBy, hed]

theorem jsonRemove_eq_some_self_of_resolve_none {root : RawJson Scalar} {path : Path}
    (h : resolve root path = none) :
    jsonRemove root path = some root := by
  cases path with
  | nil => simp [resolve, resolveBy] at h
  | cons step rest =>
    rcases editNonRootBy_noCreate_missing id .remove rfl none false (step :: rest) root h
      with hed | hed <;> simp [jsonRemove, update, updateBy, hed]

private theorem editNonRootBy_set_eq_replace_of_some (encodeKey : String → Key)
    (val : KeyedRawJson Key Scalar) (prevIsArray : Bool) :
    ∀ (path : Path) (node : KeyedRawJson Key Scalar),
      (resolveBy encodeKey node path).isSome →
      editNonRootBy encodeKey .set (some val) prevIsArray node path =
        editNonRootBy encodeKey .replace (some val) prevIsArray node path
  | [], _, _ => rfl
  | step :: rest, node, hres => by
    simp only [resolveBy] at hres
    cases hstep : resolveStepBy encodeKey node step with
    | none => simp [hstep] at hres
    | some child =>
      rw [hstep] at hres
      have ih := editNonRootBy_set_eq_replace_of_some encodeKey val
      cases step with
      | bareLabel name | quotedLabel name =>
        cases node with
        | map entries =>
          simp only [resolveStepBy] at hstep
          cases hfind : entries.toEntries.find? (fun e => e.1 == encodeKey name) with
          | none => simp [hfind] at hstep
          | some found =>
            simp only [hfind, Option.map_some, Option.some.injEq] at hstep
            subst hstep
            have hchild := ih false rest found.2 hres
            have hed := editObjEntries_find_some_eq (encodeKey name)
              (fun c => editNonRootBy encodeKey .set (some val) false c rest)
              (fun c => editNonRootBy encodeKey .replace (some val) false c rest)
              false entries.toEntries found hfind hchild
            obtain ⟨res, hres'⟩ := editObjEntries_find_some (encodeKey name)
              (fun c => editNonRootBy encodeKey .replace (some val) false c rest)
              false entries.toEntries found hfind
            simp only [editNonRootBy, Bool.false_and, hed, hres']
        | scalar _ | list _ => simp [resolveStepBy] at hstep
      | index i =>
        cases node with
        | list elems =>
          simp only [resolveStepBy] at hstep
          have hlt : i < elems.toList.length := by
            by_contra hge
            have : elems.toList[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
            rw [this] at hstep; cases hstep
          have hle : i ≤ elems.toList.length := Nat.le_of_lt hlt
          have hchild := ih true rest child hres
          have hed := editArrList_at_eq
            (fun c => editNonRootBy encodeKey .set (some val) true c rest)
            (fun c => editNonRootBy encodeKey .replace (some val) true c rest)
            false none i elems.toList child hstep hchild
          simp only [editNonRootBy, resolveArrayEditIndex, hle, ↓reduceIte, hlt,
            Bool.false_and, hed]
        | scalar _ | map _ => simp [resolveStepBy] at hstep
      | fromEnd n =>
        cases n with
        | zero => simp [resolveStepBy] at hstep
        | succ k =>
          cases node with
          | list elems =>
            simp only [resolveStepBy] at hstep
            split at hstep
            · rename_i hle
              have hlt : elems.toList.length - (k + 1) < elems.toList.length := by omega
              have hchild := ih true rest child hres
              have hed := editArrList_at_eq
                (fun c => editNonRootBy encodeKey .set (some val) true c rest)
                (fun c => editNonRootBy encodeKey .replace (some val) true c rest)
                false none (elems.toList.length - (k + 1)) elems.toList child hstep hchild
              simp only [editNonRootBy, resolveArrayEditIndex, hle, ↓reduceIte, hlt,
                Bool.false_and, hed]
            · cases hstep
          | scalar _ | map _ => simp [resolveStepBy] at hstep
      | append => simp [resolveStepBy] at hstep

theorem jsonSet_eq_jsonReplace_of_resolve_some {root : RawJson Scalar} {path : Path}
    {target : RawJson Scalar} (h : resolve root path = some target) (val : RawJson Scalar) :
    jsonSet root path val = jsonReplace root path val := by
  cases path with
  | nil => rfl
  | cons step rest =>
    have hsome : (resolveBy id root (step :: rest)).isSome := by simp [resolve] at h; simp [h]
    have hed := editNonRootBy_set_eq_replace_of_some id val false (step :: rest) root hsome
    simp [jsonSet, jsonReplace, update, updateBy, hed]

private theorem createSubstructureBy_set_eq_insert (encodeKey : String → Key)
    (val : KeyedRawJson Key Scalar) :
    ∀ path : Path,
      createSubstructureBy encodeKey .set val path =
        createSubstructureBy encodeKey .insert val path
  | [] => rfl
  | step :: rest => by
    cases step with
    | bareLabel _ | quotedLabel _ =>
      simp [createSubstructureBy, createSubstructureBy_set_eq_insert encodeKey val rest]
    | index i =>
      cases i with
      | zero => simp [createSubstructureBy, createSubstructureBy_set_eq_insert encodeKey val rest]
      | succ _ => rfl
    | fromEnd n =>
      cases n with
      | zero => simp [createSubstructureBy, createSubstructureBy_set_eq_insert encodeKey val rest]
      | succ _ => rfl
    | append =>
      simp [createSubstructureBy, createSubstructureBy_set_eq_insert encodeKey val rest]

private theorem editNonRootBy_set_eq_insert_of_none (encodeKey : String → Key)
    (val : KeyedRawJson Key Scalar) (prevIsArray : Bool) :
    ∀ (path : Path) (node : KeyedRawJson Key Scalar),
      resolveBy encodeKey node path = none →
      editNonRootBy encodeKey .set (some val) prevIsArray node path =
        editNonRootBy encodeKey .insert (some val) prevIsArray node path
  | [], _, h => by simp [resolveBy] at h
  | step :: rest, node, hres => by
    simp only [resolveBy] at hres
    cases hstep : resolveStepBy encodeKey node step with
    | none =>
      cases step with
      | bareLabel name | quotedLabel name =>
        cases node with
        | map entries =>
          simp only [resolveStepBy] at hstep
          cases hfind : entries.toEntries.find? (fun e => e.1 == encodeKey name) with
          | none =>
            have h1 := editObjEntries_find_none (encodeKey name)
              (fun c => editNonRootBy encodeKey .set (some val) false c rest)
              false entries.toEntries hfind
            have h2 := editObjEntries_find_none (encodeKey name)
              (fun c => editNonRootBy encodeKey .insert (some val) false c rest)
              false entries.toEntries hfind
            simp only [editNonRootBy, Bool.false_and, h1, h2, EditMode.createsMissing,
              ↓reduceIte, Bool.false_eq_true, createSubstructureBy_set_eq_insert]
          | some _ => simp [hfind] at hstep
        | scalar _ | list _ => rfl
      | index i =>
        cases node with
        | list elems =>
          simp only [resolveStepBy] at hstep
          have hge : elems.toList.length ≤ i := by
            by_contra hlt
            have hlt' : i < elems.toList.length := Nat.lt_of_not_le hlt
            simp [List.getElem?_eq_getElem hlt'] at hstep
          simp only [editNonRootBy, resolveArrayEditIndex]
          split
          · rename_i hle
            have hnotlt : ¬ i < elems.toList.length := by omega
            simp [hnotlt, EditMode.createsMissing, createSubstructureBy_set_eq_insert]
          · rfl
        | scalar _ | map _ => rfl
      | fromEnd n =>
        cases node with
        | list elems =>
          cases n with
          | zero =>
            simp only [editNonRootBy, resolveArrayEditIndex, Nat.zero_le, ↓reduceIte,
              Nat.sub_zero, Nat.lt_irrefl, EditMode.createsMissing,
              createSubstructureBy_set_eq_insert]
          | succ k =>
            simp only [resolveStepBy] at hstep
            split at hstep
            · rename_i hle
              have hlt : elems.toList.length - (k + 1) < elems.toList.length := by omega
              simp [List.getElem?_eq_getElem hlt] at hstep
            · rename_i hgt
              simp only [editNonRootBy, resolveArrayEditIndex, hgt, ↓reduceIte]
        | scalar _ | map _ => rfl
      | append =>
        cases node with
        | list elems =>
          simp only [editNonRootBy, resolveArrayEditIndex, Nat.lt_irrefl, ↓reduceIte,
            EditMode.createsMissing, createSubstructureBy_set_eq_insert]
        | scalar _ | map _ => rfl
    | some child =>
      rw [hstep] at hres
      have ih := editNonRootBy_set_eq_insert_of_none encodeKey val
      cases step with
      | bareLabel name | quotedLabel name =>
        cases node with
        | map entries =>
          simp only [resolveStepBy] at hstep
          cases hfind : entries.toEntries.find? (fun e => e.1 == encodeKey name) with
          | none => simp [hfind] at hstep
          | some found =>
            simp only [hfind, Option.map_some, Option.some.injEq] at hstep
            subst hstep
            have hchild := ih false rest found.2 hres
            have hed := editObjEntries_find_some_eq (encodeKey name)
              (fun c => editNonRootBy encodeKey .set (some val) false c rest)
              (fun c => editNonRootBy encodeKey .insert (some val) false c rest)
              false entries.toEntries found hfind hchild
            obtain ⟨res, hres'⟩ := editObjEntries_find_some (encodeKey name)
              (fun c => editNonRootBy encodeKey .insert (some val) false c rest)
              false entries.toEntries found hfind
            simp only [editNonRootBy, Bool.false_and, hed, hres']
        | scalar _ | list _ => simp [resolveStepBy] at hstep
      | index i =>
        cases node with
        | list elems =>
          simp only [resolveStepBy] at hstep
          have hlt : i < elems.toList.length := by
            by_contra hge
            have : elems.toList[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
            rw [this] at hstep; cases hstep
          have hle : i ≤ elems.toList.length := Nat.le_of_lt hlt
          have hchild := ih true rest child hres
          have hed := editArrList_at_eq
            (fun c => editNonRootBy encodeKey .set (some val) true c rest)
            (fun c => editNonRootBy encodeKey .insert (some val) true c rest)
            false none i elems.toList child hstep hchild
          simp only [editNonRootBy, resolveArrayEditIndex, hle, ↓reduceIte, hlt,
            Bool.false_and, hed]
        | scalar _ | map _ => simp [resolveStepBy] at hstep
      | fromEnd n =>
        cases n with
        | zero => simp [resolveStepBy] at hstep
        | succ k =>
          cases node with
          | list elems =>
            simp only [resolveStepBy] at hstep
            split at hstep
            · rename_i hle
              have hlt : elems.toList.length - (k + 1) < elems.toList.length := by omega
              have hchild := ih true rest child hres
              have hed := editArrList_at_eq
                (fun c => editNonRootBy encodeKey .set (some val) true c rest)
                (fun c => editNonRootBy encodeKey .insert (some val) true c rest)
                false none (elems.toList.length - (k + 1)) elems.toList child hstep hchild
              simp only [editNonRootBy, resolveArrayEditIndex, hle, ↓reduceIte, hlt,
                Bool.false_and, hed]
            · cases hstep
          | scalar _ | map _ => simp [resolveStepBy] at hstep
      | append => simp [resolveStepBy] at hstep

theorem jsonSet_eq_jsonInsert_of_resolve_none {root : RawJson Scalar} {path : Path}
    (h : resolve root path = none) (val : RawJson Scalar) :
    jsonSet root path val = jsonInsert root path val := by
  cases path with
  | nil => simp [resolve, resolveBy] at h
  | cons step rest =>
    have hed := editNonRootBy_set_eq_insert_of_none id val false (step :: rest) root h
    simp [jsonSet, jsonInsert, update, updateBy, hed]

theorem updateBy_fromEnd_zero_eq_append (encodeKey : String → Key) (mode : EditMode)
    (root : KeyedRawJson Key Scalar) (rest : Path) (val : Option (KeyedRawJson Key Scalar)) :
    updateBy encodeKey mode root (.fromEnd 0 :: rest) val =
      updateBy encodeKey mode root (.append :: rest) val := by
  cases root <;> simp [updateBy, editNonRootBy, resolveArrayEditIndex]

end Update

end Silmaril.Proofs.Formats.Sqlite.JsonPath
