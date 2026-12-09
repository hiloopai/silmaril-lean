module

public import Silmaril.Wasm.Wax.Full.Pipeline.Provenance.Defs

@[expose] public section

/-! # Proofs: the indexed `stableAcrossRuns` against its list specification

Proofs of `Silmaril.Wasm.Wax.Full.Pipeline.Provenance.Thms`. Each reference's index is a
left fold of `Std.HashMap.insert` over its top-level declarations. For one name, the value
it ends with is computed by `acc`, a fold over the same list that keeps only that name
(`get?_foldl`, by `Std.HashMap.get?_insert`). Started from nothing, `acc` gives the first
declaration and the number of declarations of that name (`acc_none`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Pipeline.Provenance

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Pipeline.Provenance

/-- An index: each name's first declaration and its number of declarations. -/
abbrev Index := Std.HashMap String (TopDef × Nat)

/-- The index step of `stableAcrossRuns`, as written there. -/
def step : Index → String × TopDef → Index := fun m (n, d) => match m.get? n with
  | some (d0, k) => m.insert n (d0, k + 1)
  | none => m.insert n (d, 1)

/-- The same fold, for the one name `n`. -/
def acc (n : String) : Option (TopDef × Nat) → List (String × TopDef) → Option (TopDef × Nat)
  | a, [] => a
  | a, (n', d) :: l => acc n (if n' == n then
      (match a with
        | some (d0, k) => some (d0, k + 1)
        | none => some (d, 1)) else a) l

/-- The number of declarations named `n`. -/
abbrev count (n : String) (l : List (String × TopDef)) : Nat := (l.filter (·.1 == n)).length

theorem count_cons_self (n : String) (d : TopDef) (l : List (String × TopDef)) :
    count n ((n, d) :: l) = count n l + 1 := by
  simp [count]

theorem count_cons_ne {n n' : String} (h : (n' == n) = false) (d : TopDef) (l : List (String × TopDef)) :
    count n ((n', d) :: l) = count n l := by
  simp [count, h]

theorem get?_foldl (n : String) :
    ∀ (l : List (String × TopDef)) (m : Index), (l.foldl step m).get? n = acc n (m.get? n) l
  | [], _ => rfl
  | (n', d) :: l, m => by
    rw [List.foldl_cons, get?_foldl n l]
    show acc n _ l = acc n _ l
    congr 1
    show (match m.get? n' with
      | some (d0, k) => m.insert n' (d0, k + 1)
      | none => m.insert n' (d, 1)).get? n = _
    by_cases h : n' = n
    · subst h
      cases hm : m.get? n' with
      | some e => obtain ⟨d0, k⟩ := e; simp only [Std.HashMap.get?_insert, beq_self_eq_true, ite_true]
      | none => simp only [Std.HashMap.get?_insert, beq_self_eq_true, ite_true]
    · have hb : (n' == n) = false := by simpa using h
      cases hm : m.get? n' with
      | some e => obtain ⟨d0, k⟩ := e; simp only [Std.HashMap.get?_insert, hb]; rfl
      | none => simp only [Std.HashMap.get?_insert, hb]; rfl

theorem acc_some (n : String) (d0 : TopDef) :
    ∀ (k : Nat) (l : List (String × TopDef)), acc n (some (d0, k)) l = some (d0, k + count n l)
  | k, [] => by simp [acc, count]
  | k, (n', d) :: l => by
    show acc n (if n' == n then some (d0, k + 1) else some (d0, k)) l = _
    by_cases h : n' = n
    · subst h
      simp only [beq_self_eq_true, ite_true]
      rw [acc_some n' d0 (k + 1) l, count_cons_self]
      congr 2; omega
    · have hb : (n' == n) = false := by simpa using h
      simp only [hb, Bool.false_eq_true, ite_false]
      rw [acc_some n d0 k l, count_cons_ne hb]

theorem acc_none (n : String) :
    ∀ (l : List (String × TopDef)), acc n none l = (l.lookup n).map fun d => (d, count n l)
  | [] => rfl
  | (n', d) :: l => by
    show acc n (if n' == n then some (d, 1) else none) l = _
    by_cases h : n' = n
    · subst h
      simp only [beq_self_eq_true, ite_true]
      rw [acc_some n' d 1 l, count_cons_self]
      simp only [List.lookup, beq_self_eq_true, Option.map_some]
      congr 2; omega
    · have hb : (n' == n) = false := by simpa using h
      have hb' : (n == n') = false := beq_eq_false_iff_ne.2 fun e => h e.symm
      simp only [hb, Bool.false_eq_true, ite_false]
      rw [acc_none n l, count_cons_ne hb]
      simp only [List.lookup, hb']

/-- One reference's index check, for one selected declaration: its index entry is that
declaration, counted once, exactly when it is the reference's only declaration of that
name, with the same whole definition. -/
theorem index_entry (l : List (String × TopDef)) (n : String) (d : TopDef) :
    (l.foldl step ∅).get? n = some (d, 1) ↔ l.lookup n = some d ∧ count n l = 1 := by
  rw [get?_foldl, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty, acc_none]
  cases h : l.lookup n <;> simp [eq_comm]

theorem stableAcrossRuns_iff (stable : Std.HashSet String) (fs : List Target.Text.ModuleField)
    (rfs : List (List Target.Text.ModuleField)) :
    stableAcrossRuns stable fs rfs = true ↔
      ∀ rf ∈ rfs, ∀ p ∈ (topDecls fs).filter (fun q => stable.contains q.1),
        (topDecls rf).lookup p.1 = some p.2 ∧ count p.1 (topDecls rf) = 1 := by
  unfold stableAcrossRuns
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro h rf hrf p hp
    exact (index_entry (topDecls rf) p.1 p.2).1 (h rf hrf p hp)
  · intro h rf hrf p hp
    exact (index_entry (topDecls rf) p.1 p.2).2 (h rf hrf p hp)

theorem mem_of_lookup {n : String} {d : TopDef} :
    ∀ {l : List (String × TopDef)}, l.lookup n = some d → (n, d) ∈ l
  | [], h => by simp [List.lookup] at h
  | (n', e) :: l, h => by
    by_cases hn : n = n'
    · subst hn; simp only [List.lookup, beq_self_eq_true] at h; cases h; exact List.mem_cons_self
    · have hb : (n == n') = false := beq_eq_false_iff_ne.2 hn
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- One name: a selected combined declaration `(n, d)` is, in every reference, that
reference's only top-level declaration named `n`, and its definition is `d`. -/
theorem stableAcrossRuns_decl {stable : Std.HashSet String} {fs : List Target.Text.ModuleField}
    {rfs : List (List Target.Text.ModuleField)} (h : stableAcrossRuns stable fs rfs = true)
    {n : String} {d : TopDef} (hd : (n, d) ∈ topDecls fs) (hs : stable.contains n = true) :
    ∀ rf ∈ rfs, (topDecls rf).lookup n = some d ∧ ∀ e, (n, e) ∈ topDecls rf → e = d := by
  intro rf hrf
  have ⟨hl, hc⟩ := (stableAcrossRuns_iff stable fs rfs).1 h rf hrf (n, d) (List.mem_filter.2 ⟨hd, hs⟩)
  refine ⟨hl, fun e he => ?_⟩
  -- Both `(n, e)` and `(n, d)` are in the reference's one-element list of declarations named `n`.
  have hmem : ∀ x, (n, x) ∈ topDecls rf → (n, x) ∈ (topDecls rf).filter (·.1 == n) :=
    fun x hx => List.mem_filter.2 ⟨hx, by simp⟩
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 hc
  have h1 := hmem e he
  have h2 := hmem d (mem_of_lookup hl)
  rw [hy, List.mem_singleton] at h1 h2
  exact (Prod.mk.inj (h1.trans h2.symm)).2

end Silmaril.Proofs.Wasm.Wax.Full.Pipeline.Provenance
