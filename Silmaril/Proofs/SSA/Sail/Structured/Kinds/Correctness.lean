module

public import Silmaril.SSA.Sail.Structured.Kinds.Defs

public section

namespace Silmaril.Proofs.Sail.Structured.Kinds2017

open Silmaril.Sail.Structured.Kinds2017

theorem names_nodup : (initialKindEnv.map Prod.fst).Nodup := by decide

private theorem lookup_iff (rows : List (String × List BaseKind))
    (unique : (rows.map Prod.fst).Nodup) (name : String) (ks : List BaseKind) :
    rows.lookup name = some ks ↔ (name, ks) ∈ rows := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    obtain ⟨key, kinds⟩ := row
    obtain ⟨fresh, uniq⟩ := List.nodup_cons.mp unique
    by_cases h : name = key
    · subst name
      have absent : (key, ks) ∉ rest := fun mem => fresh (List.mem_map.mpr ⟨_, mem, rfl⟩)
      simp [absent, eq_comm]
    · have ne : (name == key) = false := by simp [h]
      simp [List.lookup_cons, ne, h, ih uniq]

theorem signature_iff (name : String) (ks : List BaseKind) :
    signature name = some ks ↔ (name, ks) ∈ initialKindEnv :=
  lookup_iff initialKindEnv names_nodup name ks

variable {α : Type} {hasKind : α → BaseKind → Prop} {classify : α → Option BaseKind}

private theorem args_iff (agrees : ∀ a k, classify a = some k ↔ hasKind a k)
    (args : List α) (ks : List BaseKind) :
    args.map classify = ks.map some ↔ ArgsKinded hasKind args ks := by
  constructor
  · induction args generalizing ks with
    | nil =>
      cases ks with
      | nil => exact fun _ => .nil
      | cons => simp
    | cons a args ih =>
      cases ks with
      | nil => simp
      | cons k ks =>
        intro h
        obtain ⟨head, tail⟩ := List.cons.inj h
        exact .cons ((agrees a k).mp head) (ih ks tail)
  · intro h
    induction h with
    | nil => rfl
    | cons head _ ih => simp [ih, (agrees _ _).mpr head]

theorem checkKind_iff (agrees : ∀ a k, classify a = some k ↔ hasKind a k)
    (name : String) (args : List α) :
    checkKind classify name args = true ↔ Kinded hasKind name args := by
  unfold Kinded
  simp only [← signature_iff, ← args_iff agrees]
  cases h : signature name <;> simp [checkKind, h]

end Silmaril.Proofs.Sail.Structured.Kinds2017
