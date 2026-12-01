module

public import Silmaril.Formats.Tokenization.Literal.Defs
import all Silmaril.Formats.Tokenization.Literal.Defs
import Init.Data.List.Find
import Init.Data.List.Perm
import Init.Data.ByteArray.Lemmas

public section

namespace Silmaril.Proofs.Formats.Tokenization.Literal

open Silmaril.Formats.Tokenization.Literal
open Silmaril.Formats.Tokenization (Bytes)

universe u v

namespace Sparse

variable {α : Type u} {τ : Type v} [BEq α] [LawfulBEq α]

private theorem child_insert_other (t : SparseTrie α τ) (a b : α) (key : List α)
    (v : τ) (h : a ≠ b) : (t.insert (a :: key) v).child? b = t.child? b := by
  cases t with
  | node old children =>
    have pred : (fun e : α × SparseTrie α τ => (!(e.1 == a) && (e.1 == b))) =
        (fun e => e.1 == b) := by
      funext e
      by_cases he : e.1 = b <;> simp [he, Ne.symm h]
    simp [SparseTrie.insert, SparseTrie.child?, h, pred]

theorem lookup_insert (t : SparseTrie α τ) (key query : List α) (v : τ) :
    (t.insert key v).lookup query = if key == query then some v else t.lookup query := by
  induction key generalizing t query with
  | nil => cases t <;> cases query <;> rfl
  | cons a key ih =>
    cases query with
    | nil => cases t <;> rfl
    | cons b query =>
      by_cases h : a = b
      · subst b
        have step : (t.insert (a :: key) v).child? a =
            some ((t.child? a).getD SparseTrie.empty |>.insert key v) := by
          cases t
          simp [SparseTrie.insert, SparseTrie.child?]
        simp only [SparseTrie.lookup, step, Option.bind_some, ih, List.cons_beq_cons, beq_self_eq_true, Bool.true_and]
        split
        · rfl
        · cases hc : t.child? a <;> cases query <;> rfl
      · simp [SparseTrie.lookup, child_insert_other t a b key v h, h]

theorem lookup_ofEntries (es : List (List α × τ)) (key : List α) :
    (SparseTrie.ofEntries es).lookup key = es.lookup key := by
  induction es with
  | nil => cases key <;> rfl
  | cons entry es ih =>
    obtain ⟨k, v⟩ := entry
    change ((SparseTrie.ofEntries es).insert k v).lookup key = ((k, v) :: es).lookup key
    rw [lookup_insert, ih, List.lookup_cons]
    by_cases h : k = key
    · subst k
      simp
    · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

private theorem mem_paths_of_lookup {t : SparseTrie α τ} {key : List α} {v : τ}
    (h : t.lookup key = some v) : key ∈ SparseTrie.paths t := by
  induction key generalizing t with
  | nil =>
    cases t with
    | node old children =>
      change old = some v at h
      simp [SparseTrie.paths, h]
  | cons a key ih =>
    cases t with
    | node old children =>
      cases he : children.find? (fun e => e.1 == a) with
      | none => simp [SparseTrie.lookup, SparseTrie.child?, he] at h
      | some edge =>
        obtain ⟨b, child⟩ := edge
        have hm := List.mem_of_find?_eq_some he
        have hb : b = a := beq_iff_eq.mp (List.find?_some (p := fun e : α × SparseTrie α τ => e.1 == a) he)
        subst b
        have ht : child.lookup key = some v := by
          simpa [SparseTrie.lookup, SparseTrie.child?, he] using h
        rw [SparseTrie.paths]
        apply List.mem_append_right
        exact List.mem_flatMap.mpr
          ⟨⟨(a, child), hm⟩, by simp, List.mem_map_of_mem (ih ht)⟩

theorem mem_entries (t : SparseTrie α τ) (key : List α) (v : τ) :
    (key, v) ∈ t.entries ↔ t.lookup key = some v := by
  simp only [SparseTrie.entries, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, h, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨key, mem_paths_of_lookup h, v, h, rfl, rfl⟩

theorem ofEntries_lookup_of_graph (es : List (List α × τ)) (f : Lookup (List α) τ)
    (h : ∀ key v, (key, v) ∈ es ↔ f key = some v) :
    (SparseTrie.ofEntries es).lookup = f := by
  funext key
  rw [lookup_ofEntries]
  cases he : es.lookup key with
  | none =>
    cases hf : f key with
    | none => rfl
    | some v =>
      have hn := List.lookup_eq_none_iff.mp he (key, v) ((h key v).mpr hf)
      simp at hn
  | some v =>
    obtain ⟨left, right, rfl, _⟩ := List.lookup_eq_some_iff.mp he
    exact ((h key v).mp (List.mem_append_right _ (by simp))).symm

private theorem lookup_eq_some_of_mem {es : List (List α × τ)} {key : List α} {v : τ}
    (hd : es.Pairwise fun a b => a.1 ≠ b.1) (hm : (key, v) ∈ es) :
    es.lookup key = some v := by
  induction es with
  | nil => simp at hm
  | cons e es ih =>
    obtain ⟨k, value⟩ := e
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact List.lookup_cons_self
    · have hne := (List.pairwise_cons.mp hd).1 (key, v) hm
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm hne),
        ih (List.pairwise_cons.mp hd).2 hm]

theorem ofEntries_eq_of_ordered_lookup_eq {lt : List α → List α → Prop}
    (asymm : ∀ {a b}, lt a b → ¬ lt b a) {es fs : List (List α × τ)}
    (he : es.Pairwise fun a b => lt a.1 b.1) (hf : fs.Pairwise fun a b => lt a.1 b.1)
    (h : (SparseTrie.ofEntries es).lookup = (SparseTrie.ofEntries fs).lookup) :
    SparseTrie.ofEntries es = SparseTrie.ofEntries fs := by
  have distinct {a b : List α × τ} (hab : lt a.1 b.1) : a.1 ≠ b.1 := fun heq =>
    asymm hab (by simpa only [heq] using hab)
  have graph {xs : List (List α × τ)} (hx : xs.Pairwise fun a b => lt a.1 b.1)
      (key : List α) (v : τ) : (key, v) ∈ xs ↔ xs.lookup key = some v := by
    refine ⟨lookup_eq_some_of_mem (hx.imp distinct), ?_⟩
    intro hw
    obtain ⟨pre, post, rfl, _⟩ := List.lookup_eq_some_iff.mp hw
    exact List.mem_append_right _ (by simp)
  have nodup {xs : List (List α × τ)} (hx : xs.Pairwise fun a b => lt a.1 b.1) :
      xs.Nodup := hx.imp fun hab heq => distinct hab (congrArg Prod.fst heq)
  have perm := (List.perm_ext_iff_of_nodup (nodup he) (nodup hf)).mpr
    (fun (key, v) => by rw [graph he, graph hf, ← lookup_ofEntries es, ← lookup_ofEntries fs, h])
  exact congrArg SparseTrie.ofEntries (List.Perm.eq_of_pairwise
    (fun _ _ _ _ hab hba => False.elim (asymm hab hba)) he hf perm)

theorem lookup_erase (t : SparseTrie α τ) :
    t.erase.lookup = fun key => (t.lookup key).map (fun _ => ()) := by
  apply ofEntries_lookup_of_graph
  intro key v
  cases v
  cases h : t.lookup key <;> simp [List.mem_map, Prod.exists, mem_entries, h]

theorem lookup_union (t u : SparseTrie α τ) :
    (t.union u).lookup = t.lookup.union u.lookup := by
  have rep (t : SparseTrie α τ) := ofEntries_lookup_of_graph t.entries t.lookup (mem_entries t)
  funext key
  rw [SparseTrie.union, lookup_ofEntries, List.lookup_append,
    ← lookup_ofEntries t.entries, ← lookup_ofEntries u.entries, rep t, rep u]
  rfl

theorem lookup_filter (t : SparseTrie α τ) (keep : List α → τ → Bool) :
    (t.filter keep).lookup = fun key => (t.lookup key).filter (keep key) := by
  apply ofEntries_lookup_of_graph
  intro key v
  simp [mem_entries, Option.filter_eq_some_iff, and_comm]

end Sparse

variable {τ : Type v}

theorem child_toFunctional (t : ByteTrie τ) (b : UInt8) :
    t.toFunctional.child? b = (t.child? b).map ByteTrie.toFunctional := by
  cases t with
  | node terminal children =>
    rw [ByteTrie.toFunctional]
    simp only [FunctionalByteTrie.child?, SparseTrie.child?]
    split <;> rename_i h <;> simp [h]

theorem lookup_toFunctional (t : ByteTrie τ) : t.toFunctional.lookup = t.lookup := by
  funext key
  induction key generalizing t with
  | nil => cases t <;> simp [ByteTrie.toFunctional, FunctionalByteTrie.lookup,
      FunctionalByteTrie.terminal, SparseTrie.lookup, SparseTrie.terminal]
  | cons b key ih =>
    simp only [FunctionalByteTrie.lookup, child_toFunctional, SparseTrie.lookup]
    cases h : t.child? b with
    | none => rfl
    | some child => exact ih child

private theorem pack_utf8 (s : String) : (utf8 s).toByteArray = s.toByteArray := by
  apply ByteArray.ext
  exact Array.toList_inj.mp (by simp [utf8])

theorem decode_utf8_iff {bs : Bytes} {s : String} :
    String.fromUTF8? bs.toByteArray = some s ↔ utf8 s = bs := by
  constructor
  · unfold String.fromUTF8?
    split
    · intro h
      rw [← Option.some.inj h]
      simp [utf8, String.fromUTF8]
    · simp
  · rintro rfl
    simp [pack_utf8, String.fromUTF8?, s.isValidUTF8]

theorem utf8_eq_iff {s t : String} : utf8 s = utf8 t ↔ s = t := by
  constructor
  · intro h
    have hs := decode_utf8_iff.mpr h
    have ht : String.fromUTF8? (utf8 t).toByteArray = some t := decode_utf8_iff.mpr rfl
    exact Option.some.inj (hs.symm.trans ht)
  · rintro rfl
    rfl

theorem utf8_prefix_iff {s t : String} : utf8 s <+: utf8 t ↔ s.toList <+: t.toList := by
  constructor
  · rintro ⟨bs, h⟩
    apply List.isPrefix_of_utf8Encode_append_eq_utf8Encode bs.toByteArray
    rw [String.utf8Encode_toList, String.utf8Encode_toList, ← pack_utf8 s, ← pack_utf8 t, ← h]
    exact List.toByteArray_append.symm
  · rintro ⟨cs, h⟩
    refine ⟨cs.utf8Encode.data.toList, ?_⟩
    simp [utf8, ← String.utf8Encode_toList, ← h, List.utf8Encode_append]

theorem char_lookup_ofEntries (es : List (String × τ)) (s : String) :
    (CharTrie.ofEntries es).lookup s = es.lookup s := by
  simp only [CharTrie.ofEntries, CharTrie.lookup, Sparse.lookup_ofEntries]
  induction es with
  | nil => rfl
  | cons entry es ih =>
    obtain ⟨k, v⟩ := entry
    have h : (s.toList == k.toList) = (s == k) :=
      Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, String.toList_inj])
    simp [List.lookup_cons, ih, h]

theorem lookup_lower (t : CharTrie τ) : t.lower.lookup = utf8Lookup t.lookup := by
  apply Sparse.ofEntries_lookup_of_graph
  intro bs v
  simp only [List.mem_map, Prod.exists, Prod.mk.injEq, Sparse.mem_entries,
    utf8Lookup, Option.bind_eq_some_iff, decode_utf8_iff]
  constructor
  · rintro ⟨cs, value, hv, hb, rfl⟩
    exact ⟨String.ofList cs, hb, by simpa [CharTrie.lookup] using hv⟩
  · rintro ⟨s, hs, hv⟩
    exact ⟨s.toList, v, hv, by simpa using hs, rfl⟩

end Silmaril.Proofs.Formats.Tokenization.Literal

end
