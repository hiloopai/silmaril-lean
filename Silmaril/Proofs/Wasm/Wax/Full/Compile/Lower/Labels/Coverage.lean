module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Labels.Fresh

@[expose] public section

/-! # Exact coverage and the scope of a synthetic loop name -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Labels

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions
open Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Labels

variable {ι : Type}

theorem collect_eq (i : Instr ι) :
    collect i = binders i.desc ++ (instrChildren i.desc).flatMap collect := by
  rw [collect.eq_1, List.flatMap_subtype (g := collect) (fun _ _ => rfl), List.unattach_attach]

theorem mem_collect (x : String) (i : Instr ι) : x ∈ collect i ↔ Defines x i := by
  induction i using collect.induct with
  | case1 i ih =>
    rw [collect_eq, List.mem_append, List.mem_flatMap]
    constructor
    · rintro (h | ⟨j, child, h⟩)
      · exact .here h
      · exact .nested child ((ih j child).mp h)
    · intro h
      cases h with
      | here h => exact .inl h
      | nested child h => exact .inr ⟨_, child, (ih _ child).mpr h⟩

theorem fresh_while (T : Typing) (s : LState) (l : Option Label) (c : Instr ι)
    (step : Option (Instr ι)) (body : List (Instr ι)) :
    ∃ name, ((freshLoopLabel (avoid l c step body)).run T).run s = .ok (name, s) ∧
      name ∉ s.labels ∧ name ∉ (l.map (·.desc)).toList ∧
      ∀ i ∈ [c] ++ step.toList ++ body, ¬ Defines name i := by
  obtain ⟨k, _, _, run, free, _⟩ := fresh T s (avoid l c step body)
  simp only [avoid, List.mem_append, not_or] at free
  refine ⟨_, run, free.1, free.2.1, ?_⟩
  intro i hi h
  exact free.2.2 (List.mem_flatMap.mpr ⟨i, hi, (mem_collect _ _).mpr h⟩)

private theorem lift_idx {m n : Option Nat} :
    m.map (· + 1) = n.map (· + 1) ↔ m = n := by
  cases m <;> cases n <;> simp

theorem lookup_iff (inner outer : List (Option String)) (x a b : String) (diff : a ≠ b) :
    (inner ++ some a :: outer).idxOf? (some x) =
      (inner ++ some b :: outer).idxOf? (some x) ↔
    some x ∈ inner ∨ (x ≠ a ∧ x ≠ b) := by
  induction inner with
  | nil =>
    simp only [List.nil_append, List.idxOf?_cons, beq_iff_eq, Option.some.injEq,
      List.not_mem_nil, false_or]
    cases outer.idxOf? (some x) <;> by_cases ha : x = a <;> by_cases hb : x = b <;>
      simp_all [eq_comm]
  | cons l inner ih =>
    simp only [List.cons_append, List.idxOf?_cons, beq_iff_eq, List.mem_cons]
    by_cases e : l = some x
    · simp [e]
    · simp only [e, Ne.symm e, ↓reduceIte, false_or, lift_idx, ih]

theorem while_lookup (T : Typing) (s : LState) (l : Option Label) (c : TypedInstr)
    (step : Option TypedInstr) (body : List TypedInstr) :
    ∃ a b, ((freshLoopLabel ((l.map (·.desc)).toList ++
        labelsIn ([c] ++ step.toList ++ body))).run T).run s = .ok (a, s) ∧
      ((freshLoopLabel (avoid l c step body)).run T).run s = .ok (b, s) ∧
      ∀ (inner outer : List (Option String)) (x : String), some x ∈ inner ∨ x ∈ s.labels →
        (inner ++ some a :: outer).idxOf? (some x) =
          (inner ++ some b :: outer).idxOf? (some x) := by
  obtain ⟨k, _, _, old, free, _⟩ :=
    fresh T s ((l.map (·.desc)).toList ++ labelsIn ([c] ++ step.toList ++ body))
  obtain ⟨b, new, hb, _⟩ := fresh_while T s l c step body
  refine ⟨_, b, old, new, ?_⟩
  intro inner outer x bound
  by_cases eq : candidate k = b
  · rw [eq]
  apply (lookup_iff inner outer x _ _ eq).mpr
  exact bound.imp_right fun hx =>
    ⟨fun e => free (List.mem_append_left _ (e ▸ hx)), fun e => hb (e ▸ hx)⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Labels
