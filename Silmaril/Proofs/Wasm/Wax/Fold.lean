module

public import Silmaril.Wasm.Wax.Fold.Defs

/-! # Proofs: folded forests and their postfix sequences

See `Silmaril.Wasm.Wax.Fold.Thms` for the statements.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Fold.Proofs

open Silmaril.Wasm.Wax.Fold

variable {α : Type} {A : Arity α}

theorem flattenForest_append (ts us : List (Tree α)) :
    flattenForest (ts ++ us) = flattenForest ts ++ flattenForest us := by
  induction ts with
  | nil => simp [flattenForest]
  | cons t ts ih => simp [flattenForest, ih]

theorem flatten_node (op : α) (args : List (Tree α)) :
    flatten (.node op args) = flattenForest args ++ [op] := by
  simp [flatten]

theorem argsWF_mem : ∀ (args : List (Tree α)), ArgsWF A args →
    ∀ t ∈ args, Tree.WF A t ∧ A.outs t.op = 1
  | [], _ => by simp
  | t :: ts, h => by
    cases h with
    | cons ht hv hts =>
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ⟨ht, hv⟩
      · exact argsWF_mem ts hts u hu

theorem topValues_values {args : List (Tree α)} (h : ∀ t ∈ args, A.outs t.op = 1)
    (st : List (Tree α)) : topValues A (args.reverse ++ st) = args.length + topValues A st := by
  induction args generalizing st with
  | nil => simp
  | cons t ts ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    rw [ih (fun u hu => h u (by simp [hu]))]
    simp [topValues, h t (by simp)]
    omega

mutual
theorem decode_flatten_tree : ∀ (t : Tree α), Tree.WF A t → ∀ (rest : List α) (st : List (Tree α)),
    decodeAux A (flatten t ++ rest) st = decodeAux A rest (t :: st)
  | .node op args, h, rest, st => by
    cases h with
    | node len hargs =>
      rw [flatten_node, List.append_assoc, List.singleton_append,
        decode_flatten_args args hargs (op :: rest) st]
      have hv := topValues_values (fun t ht => (argsWF_mem args hargs t ht).2) st
      have htake : (args.reverse ++ st).take (A.ins op) = args.reverse := by
        rw [← len]; simp
      have hdrop : (args.reverse ++ st).drop (A.ins op) = st := by
        rw [← len]; simp
      simp only [decodeAux]
      split
      · rw [htake, hdrop, List.reverse_reverse]
      · omega

theorem decode_flatten_args : ∀ (args : List (Tree α)), ArgsWF A args →
    ∀ (rest : List α) (st : List (Tree α)),
    decodeAux A (flattenForest args ++ rest) st = decodeAux A rest (args.reverse ++ st)
  | [], _, rest, st => by simp [flattenForest]
  | t :: ts, h, rest, st => by
    cases h with
    | cons ht _ hts =>
      simp only [flattenForest, List.append_assoc]
      rw [decode_flatten_tree t ht, decode_flatten_args ts hts]
      simp
end

theorem decode_flatten_forest {ts : List (Tree α)} (h : ForestWF A ts) (rest : List α)
    (st : List (Tree α)) :
    decodeAux A (flattenForest ts ++ rest) st = decodeAux A rest (ts.reverse ++ st) := by
  induction ts generalizing st with
  | nil => simp [flattenForest]
  | cons t ts ih =>
    simp only [flattenForest, List.append_assoc]
    rw [decode_flatten_tree t (h t (by simp)) _ st, ih (fun u hu => h u (by simp [hu]))]
    simp

theorem decode_flattenForest {ts : List (Tree α)} (h : ForestWF A ts) :
    decode A (flattenForest ts) = some ts := by
  have := decode_flatten_forest h [] []
  simp only [List.append_nil] at this
  rw [decode, this]
  simp [decodeAux]

theorem flattenForest_injective {ts us : List (Tree α)} (hts : ForestWF A ts) (hus : ForestWF A us)
    (h : flattenForest ts = flattenForest us) : ts = us := by
  have h₁ := decode_flattenForest hts
  rw [h, decode_flattenForest hus] at h₁
  exact (Option.some.inj h₁).symm

/-! ## The image -/

theorem take_values {st : List (Tree α)} {n : Nat} (h : n ≤ topValues A st) :
    ∀ t ∈ st.take n, A.outs t.op = 1 := by
  induction st generalizing n with
  | nil => simp
  | cons s st ih =>
    cases n with
    | zero => simp
    | succ n =>
      intro t ht
      simp only [topValues] at h
      split at h
      · rename_i hs
        simp only [List.take_succ_cons, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact hs
        · exact ih (by omega) t ht
      · omega

theorem topValues_drop {st : List (Tree α)} {n : Nat} (h : n ≤ topValues A st) :
    topValues A (st.drop n) = topValues A st - n := by
  induction st generalizing n with
  | nil => simp [topValues]
  | cons s st ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [topValues] at h ⊢
      split at h
      · rename_i hs
        simp only [List.drop_succ_cons, hs, ite_true]
        rw [ih (by omega)]
        omega
      · omega

theorem argsWF_of {l : List (Tree α)} (hwf : ∀ t ∈ l, Tree.WF A t)
    (hv : ∀ t ∈ l, A.outs t.op = 1) : ArgsWF A l := by
  induction l with
  | nil => exact .nil
  | cons t l ih =>
    exact .cons (hwf t (by simp)) (hv t (by simp))
      (ih (fun u hu => hwf u (by simp [hu])) (fun u hu => hv u (by simp [hu])))

theorem decodeAux_isSome (xs : List α) (st : List (Tree α)) :
    (decodeAux A xs st).isSome = stackable A xs (topValues A st) := by
  induction xs generalizing st with
  | nil => simp [decodeAux, stackable]
  | cons x xs ih =>
    simp only [decodeAux, stackable]
    split
    · rename_i hle
      rw [ih]
      simp only [hle, decide_true, Bool.true_and]
      congr 1
      by_cases hx : A.outs x = 1 <;> simp [topValues, Tree.op, hx, topValues_drop hle]
    · rename_i hle
      simp [hle]

theorem decodeAux_sound {xs : List α} {st ts : List (Tree α)} (h : decodeAux A xs st = some ts)
    (hst : ∀ t ∈ st, Tree.WF A t) :
    ForestWF A ts ∧ flattenForest ts = flattenForest st.reverse ++ xs := by
  induction xs generalizing st with
  | nil =>
    simp only [decodeAux, Option.some.injEq] at h
    subst h
    exact ⟨fun t ht => hst t (by simpa using ht), by simp⟩
  | cons x xs ih =>
    simp only [decodeAux] at h
    split at h
    · rename_i hle
      have hlen : (st.take (A.ins x)).length = A.ins x := by
        simp; exact Nat.le_trans hle (by
          clear h ih hst hle
          induction st with
          | nil => simp [topValues]
          | cons s st ih => simp only [topValues, List.length_cons]; split <;> omega)
      have hnode : Tree.WF A (.node x (st.take (A.ins x)).reverse) := by
        refine .node (by simp [hlen]) (argsWF_of ?_ ?_)
        · intro t ht; exact hst t (List.mem_of_mem_take (List.mem_reverse.mp ht))
        · intro t ht; exact take_values hle t (List.mem_reverse.mp ht)
      obtain ⟨hwf, hflat⟩ := ih h (by
        intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact hnode
        · exact hst t (List.mem_of_mem_drop ht))
      refine ⟨hwf, ?_⟩
      rw [hflat]
      conv => rhs; rw [← List.take_append_drop (A.ins x) st]
      simp only [List.reverse_cons, List.reverse_append, flattenForest_append, flatten_node,
        flattenForest, List.append_nil, List.append_assoc, List.singleton_append]
    · cases h

theorem image_iff (xs : List α) :
    (∃ ts, ForestWF A ts ∧ flattenForest ts = xs) ↔ Stackable A xs := by
  constructor
  · rintro ⟨ts, hwf, rfl⟩
    have h := decodeAux_isSome (A := A) (flattenForest ts) []
    rw [show decodeAux A (flattenForest ts) [] = decode A (flattenForest ts) from rfl,
      decode_flattenForest hwf] at h
    simpa [Stackable, topValues] using h.symm
  · intro hs
    have h := decodeAux_isSome (A := A) xs []
    simp only [topValues] at h
    rw [show stackable A xs 0 = true from hs] at h
    obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hwf, hflat⟩ := decodeAux_sound hts (by simp)
    exact ⟨ts, hwf, by simpa [flattenForest] using hflat⟩

theorem flatten_decode {xs : List α} {ts : List (Tree α)} (h : decode A xs = some ts) :
    ForestWF A ts ∧ flattenForest ts = xs := by
  obtain ⟨hwf, hflat⟩ := decodeAux_sound h (by simp)
  exact ⟨hwf, by simpa [flattenForest] using hflat⟩

end Silmaril.Wasm.Wax.Fold.Proofs

namespace Silmaril.Wasm.Wax.Fold.Proofs

open Silmaril.Wasm.Wax.Fold

theorem moduleStackable_sound {w : Silmaril.Wasm.Module} (h : moduleStackable w = true)
    {f : Silmaril.Wasm.Func} (hf : f ∈ w.funcs) :
    ∃ (ctx : SigCtx) (ts : List (Tree Silmaril.Wasm.Instr)),
      ForestWF (wasmArity ctx) ts ∧ flattenForest ts = f.body := by
  unfold moduleStackable at h
  have hd := List.all_eq_true.mp h f hf
  simp only [deepStackable, Bool.and_eq_true] at hd
  obtain ⟨ts, hwf, hflat⟩ := (image_iff (A := wasmArity _) f.body).mpr hd.1
  exact ⟨_, ts, hwf, hflat⟩

end Silmaril.Wasm.Wax.Fold.Proofs
