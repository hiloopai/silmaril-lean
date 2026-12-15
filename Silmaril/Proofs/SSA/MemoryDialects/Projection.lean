module

public import Silmaril.SSA.MemoryDialects.History.Defs

/-! Evaluate a write history at the maximum of an increasing prefix. -/

@[expose] public section
namespace Silmaril.Proofs.SSA.MemoryDialects.History
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.History

variable {V : Type} {h m : Heap V} {P K W : Past V} {a : Nat}
  {o : Option V} {src : Option (Write V)}

theorem widen (see : Source h P P a o src) (issued : P ⊆ W) (bound : K ⊆ P) :
    Source h W K a o src := by
  cases see with
  | initial empty => exact .initial (fun y hy => empty y (bound hy))
  | message has eq latest => exact .message (issued has) eq (fun y hy => latest y (bound hy))

theorem reflects_empty (h : Heap V) : Reflects h ∅ h :=
  fun _ => ⟨none, .initial (by simp)⟩

theorem source_empty (see : Source h W K a o src) (miss : ∀ x ∈ W, x.addr ≠ a) : o = h a := by
  cases see with
  | initial => rfl
  | message has eq => exact (miss _ has eq).elim

theorem reflects_insert (ref : Reflects h P m) (x : Write V)
    (later : ∀ y ∈ P, y.addr = x.addr → y.rank ≤ x.rank) :
    Reflects h (insert x P) (Function.update m x.addr (some x.value)) := by
  intro b
  by_cases eq : b = x.addr
  · subst b
    rw [Function.update_self]
    refine ⟨some x, .message (.inl rfl) rfl ?_⟩
    rintro y (rfl | hy) same
    · exact le_rfl
    · exact later y hy same
  · rw [Function.update_of_ne eq]
    obtain ⟨z, see⟩ := ref b
    generalize m b = v at see ⊢
    cases see with
    | initial miss =>
      exact ⟨none, .initial (fun y hy => hy.elim (fun e => e ▸ Ne.symm eq) (miss y))⟩
    | message has same max =>
      refine ⟨_, .message (.inr has) same ?_⟩
      rintro y (rfl | hy) atAddr
      · exact (eq atAddr.symm).elim
      · exact max y hy atAddr

theorem reflects_direct (ref : Reflects h P m) (miss : ∀ x ∈ P, x.addr ≠ a) (v : V) :
    Reflects (Function.update h a (some v)) P (Function.update m a (some v)) := by
  intro b
  by_cases eq : b = a
  · subst b
    exact ⟨none, by simpa using Source.initial (h := Function.update h a (some v)) miss⟩
  · rw [Function.update_of_ne eq]
    obtain ⟨z, see⟩ := ref b
    generalize m b = w at see ⊢
    cases see with
    | initial no =>
      exact ⟨none, by simpa [eq] using Source.initial (h := Function.update h a (some v)) no⟩
    | message has same max => exact ⟨_, .message has same max⟩

def erase (x : Write V) : Nat × V := (x.addr, x.value)

def including (P : Past V) (xs : List (Write V)) : Past V := {x | x ∈ P ∨ x ∈ xs}

theorem reflects_overlay (ref : Reflects h P m) (xs : List (Write V))
    (sorted : xs.Pairwise (fun x y => x.rank < y.rank))
    (later : ∀ y ∈ P, ∀ x ∈ xs, y.rank < x.rank) :
    Reflects h (including P xs) (overlay m (xs.map erase)) := by
  induction xs generalizing m P with
  | nil => simpa [including, overlay] using ref
  | cons x xs ih =>
    have eq : including P (x :: xs) = including (insert x P) xs := by
      ext y
      simp [including, or_left_comm, or_assoc]
    rw [eq]
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    apply ih (reflects_insert ref x (fun y hy _ => (later y hy x (.head _)).le)) tail
    rintro y (rfl | hy) z hz
    · exact first z hz
    · exact later y hy z (.tail _ hz)

end Silmaril.Proofs.SSA.MemoryDialects.History
