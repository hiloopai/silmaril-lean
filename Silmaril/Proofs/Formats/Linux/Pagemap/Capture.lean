module

public import Silmaril.Formats.Linux.Pagemap.Capture.Defs
import Init.Omega
import Init.Data.List.Pairwise

public section

namespace Silmaril.Proofs.Formats.Linux.Pagemap

open Silmaril.Formats.Linux.Pagemap
open WindowIndex

variable {α : Type}

theorem arrayLookup_eq_none_iff (table : ArrayTable α) (key : Nat) :
    table.lookup key = none ↔ key < table.first ∨ stop table ≤ key := by
  by_cases h : table.first ≤ key
  · simp only [ArrayTable.lookup, ite_eq_left h, Array.getElem?_eq_none_iff, stop]
    omega
  · simp [ArrayTable.lookup, h, Nat.lt_of_not_ge h]

private theorem lower_le_of_mem {lower : Nat} {windows : List (ArrayTable α)}
    (ordered : OrderedFrom lower windows) {table : ArrayTable α} (mem : table ∈ windows) :
    lower ≤ table.first := by
  induction windows generalizing lower with
  | nil => simp at mem
  | cons head rest ih =>
    have ⟨first, tail⟩ := ordered
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first
    · have := ih tail mem
      unfold stop at this
      omega

private theorem ordered_pairwise {lower : Nat} {windows : List (ArrayTable α)}
    (ordered : OrderedFrom lower windows) :
    windows.Pairwise (fun left right => stop left ≤ right.first) := by
  induction windows generalizing lower with
  | nil => exact .nil
  | cons head rest ih =>
    have ⟨_, tail⟩ := ordered
    exact .cons (fun _ mem => lower_le_of_mem tail mem) (ih tail)

private theorem search_eq_some_iff (windows : Array (ArrayTable α)) (key : Nat) (value : α)
    (ordered : OrderedFrom 0 windows.toList) (fuel lo hi : Nat)
    (hsize : hi ≤ windows.size) (hfuel : hi - lo ≤ fuel) :
    search windows key fuel lo hi = some value ↔
      ∃ (i : Nat) (hlt : i < windows.size), lo ≤ i ∧ i < hi ∧ windows[i].lookup key = some value := by
  have before {i j : Nat} (hi : i < windows.size) (hj : j < windows.size) (hij : i < j) :
      stop (windows[i]'hi) ≤ (windows[j]'hj).first := by
    have h := (ordered_pairwise ordered).rel_getElem_of_lt (i := i) (j := j)
      (by simpa using hi) (by simpa using hj) hij
    simpa using h
  have hit {i : Nat} (hi : i < windows.size) (h : windows[i].lookup key = some value) :
      windows[i].first ≤ key ∧ key < stop windows[i] := by
    have hn : windows[i].lookup key ≠ none := by simp [h]
    have := mt (arrayLookup_eq_none_iff windows[i] key).mpr hn
    omega
  induction fuel generalizing lo hi with
  | zero =>
    simp only [search, reduceCtorEq, false_iff]
    rintro ⟨i, _, hlo, hhi, _⟩
    omega
  | succ fuel ih =>
    by_cases h : lo < hi
    · let mid := lo + (hi - lo) / 2
      have hm : mid < windows.size := by dsimp [mid]; omega
      have hmidLo : lo ≤ mid := by dsimp [mid]; omega
      have hmidHi : mid < hi := by dsimp [mid]; omega
      simp only [search, ite_eq_left h, ← show mid = lo + (hi - lo) / 2 from rfl,
        Array.getElem?_eq_getElem hm]
      by_cases left : key < windows[mid].first
      · have leftFuel : mid - lo ≤ fuel := by dsimp [mid]; omega
        rw [ite_eq_left left, propext (ih lo mid (by omega) leftFuel)]
        constructor
        · rintro ⟨i, hlt, hlo, hhi, found⟩
          exact ⟨i, hlt, hlo, by omega, found⟩
        · rintro ⟨i, hlt, hlo, hhi, found⟩
          have hstart := (hit hlt found).1
          have hltmid : i < mid := by
            apply Nat.lt_of_not_ge
            intro hge
            rcases Nat.eq_or_lt_of_le hge with rfl | hltmid
            · omega
            · have order := before hm hlt hltmid
              unfold stop at order
              omega
          exact ⟨i, hlt, hlo, hltmid, found⟩
      · rw [ite_eq_right left]
        by_cases right : stop windows[mid] ≤ key
        · have rightFuel : hi - (mid + 1) ≤ fuel := by dsimp [mid]; omega
          rw [ite_eq_left right, propext (ih (mid + 1) hi hsize rightFuel)]
          constructor
          · rintro ⟨i, hlt, hlo, hhi, found⟩
            exact ⟨i, hlt, by omega, hhi, found⟩
          · rintro ⟨i, hlt, hlo, hhi, found⟩
            have hend := (hit hlt found).2
            have hgtmid : mid < i := by
              apply Nat.lt_of_not_ge
              intro hle
              rcases Nat.eq_or_lt_of_le hle with rfl | hltmid
              · omega
              · have order := before hlt hm hltmid
                unfold stop at order right hend
                omega
            exact ⟨i, hlt, by omega, hhi, found⟩
        · rw [ite_eq_right right]
          constructor
          · exact fun found => ⟨mid, hm, hmidLo, hmidHi, found⟩
          · rintro ⟨i, hlt, _, _, found⟩
            have ⟨hstart, hend⟩ := hit hlt found
            rcases Nat.lt_trichotomy i mid with hltmid | rfl | hgtmid
            · have := before hlt hm hltmid
              omega
            · exact found
            · have := before hm hlt hgtmid
              omega
    · simp only [search, ite_eq_right h, reduceCtorEq, false_iff]
      rintro ⟨i, _, hlo, hhi, _⟩
      omega

theorem windowLookup_eq_some_iff (index : WindowIndex α) (key : Nat) (value : α) :
    index.lookup key = some value ↔
      ∃ table ∈ index.windows, table.lookup key = some value := by
  rw [WindowIndex.lookup, search_eq_some_iff _ _ _ index.ordered _ _ _ (by omega) (by omega)]
  simp only [Nat.zero_le, true_and]
  constructor
  · rintro ⟨i, hlt, _, found⟩
    exact ⟨_, Array.mem_iff_getElem.mpr ⟨i, hlt, rfl⟩, found⟩
  · rintro ⟨table, mem, found⟩
    obtain ⟨i, hlt, rfl⟩ := Array.mem_iff_getElem.mp mem
    exact ⟨i, hlt, hlt, found⟩

theorem windowLookup_eq_none_iff (index : WindowIndex α) (key : Nat) :
    index.lookup key = none ↔
      ∀ table ∈ index.windows, key < table.first ∨ stop table ≤ key := by
  constructor
  · intro absent table mem
    apply (arrayLookup_eq_none_iff table key).mp
    cases found : table.lookup key with
    | none => rfl
    | some record =>
      have := (windowLookup_eq_some_iff index key record).mpr ⟨table, mem, found⟩
      simp [absent] at this
  · intro outside
    cases found : index.lookup key with
    | none => rfl
    | some record =>
      obtain ⟨table, mem, hit⟩ := (windowLookup_eq_some_iff index key record).mp found
      have := (arrayLookup_eq_none_iff table key).mpr (outside table mem)
      simp [hit] at this

private theorem mem_mapM {β γ ε : Type} (f : β → Except ε γ) {inputs : List β}
    {outputs : List γ} (h : inputs.mapM f = .ok outputs) (output : γ) :
    output ∈ outputs ↔ ∃ input ∈ inputs, f input = .ok output := by
  induction inputs generalizing outputs with
  | nil =>
    cases h
    simp
  | cons input inputs ih =>
    rw [List.mapM_cons] at h
    change ((f input).bind fun v => (inputs.mapM f).map (List.cons v)) = .ok outputs at h
    cases hf : f input with
    | error e => simp [hf, Except.bind] at h
    | ok value =>
      cases hs : inputs.mapM f with
      | error e => simp [hf, hs, Except.bind, Except.map] at h
      | ok values =>
        have eq : value :: values = outputs := by
          simpa [hf, hs, Except.bind, Except.map] using h
        subst outputs
        constructor
        · intro mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨input, List.mem_cons_self, hf⟩
          · obtain ⟨a, ma, fa⟩ := (ih hs).mp mem
            exact ⟨a, List.mem_cons_of_mem _ ma, fa⟩
        · rintro ⟨a, ma, fa⟩
          rcases List.mem_cons.mp ma with rfl | ma
          · rw [hf] at fa
            cases fa
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ ((ih hs).mpr ⟨a, ma, fa⟩)

theorem parseWindows_lookup_eq_some_iff (file : ProcFile) (order : ByteOrder)
    (captures : List WordCapture) (index : WindowIndex file.Record)
    (parsed : file.parseWindows order captures = .ok index) (key : file.Key) (value : file.Record) :
    index.lookup (file.keyNumber key) = some value ↔
      ∃ capture ∈ captures, file.lookup order capture key = .ok (some value) := by
  change ((captures.mapM fun capture =>
    (file.parseArray order capture).mapError (WindowError.word capture.window)).bind
      WindowIndex.ofArrays) = .ok index at parsed
  cases hm : captures.mapM (fun capture =>
      (file.parseArray order capture).mapError (WindowError.word capture.window)) with
  | error reason => simp [hm, Except.bind] at parsed
  | ok tables =>
    simp only [hm, Except.bind] at parsed
    have windows : index.windows = tables.toArray := by
      unfold WindowIndex.ofArrays at parsed
      split at parsed
      · cases parsed
        rfl
      · contradiction
    rw [windowLookup_eq_some_iff, windows]
    simp only [List.mem_toArray, mem_mapM _ hm, ProcFile.lookup, WordBytes.lookup_eq_parseArray]
    constructor
    · rintro ⟨table, ⟨capture, mem, hparse⟩, found⟩
      cases ht : file.parseArray order capture with
      | error reason => simp [ht, Except.mapError] at hparse
      | ok result =>
        have eq : result = table := by simpa [ht, Except.mapError] using hparse
        subst table
        refine ⟨capture, mem, ?_⟩
        change (file.parseArray order capture).map _ = _
        simp [ht, Except.map, found]
    · rintro ⟨capture, mem, found⟩
      change (file.parseArray order capture).map _ = _ at found
      cases ht : file.parseArray order capture with
      | error reason => simp [ht, Except.map] at found
      | ok table => exact ⟨table, ⟨capture, mem, by simp [ht, Except.mapError]⟩,
          by simpa [ht, Except.map] using found⟩

end Silmaril.Proofs.Formats.Linux.Pagemap
