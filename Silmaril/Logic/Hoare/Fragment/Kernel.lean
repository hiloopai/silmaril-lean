module

public import Silmaril.Logic.Hoare.Fragment.Semantics

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

universe u s

/-- A fragment specified directly by its boundary behavior.
The indices are retained even when two state spaces coincide. -/
structure Kernel {I : Type u} (S : I → Type s) (E : Type s) (i j : I) where
  run : S i → Behavior (S j ⊕ E)

namespace Kernel

variable {I : Type u} (S : I → Type s) (E : Type s)

@[implicit_reducible] def program : Program := Program.of (Kernel S E)

instance : Algebra (program S E) where
  out i := i
  skip _ := ⟨fun x => .done (.inl x)⟩
  seq a b := ⟨fun x => (a.run x).andThen b.run⟩

@[implicit_reducible] def semantics : Interpretation (program S E) where
  State := S
  Escape := E
  eval a := a.run

instance : Compositional (semantics S E) := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
instance : Lawful (program S E) := (semantics S E).lawful
instance : Respects (semantics S E).logic := (semantics S E).respects

variable {S E} {i j k : I}

def next (f : S i → S j) : (program S E).Code i j :=
  ⟨fun x => .done (.inl (f x))⟩

def leave (f : S i → E) : (program S E).Code i j :=
  ⟨fun x => .done (.inr (f x))⟩

@[simp] theorem next_seq (f : S i → S j) (b : (program S E).Code j k) (x : S i) :
    (Algebra.seq (next f) b).run x = b.run (f x) :=
  Behavior.fallthrough _ _

@[simp] theorem leave_seq (f : S i → E) (b : (program S E).Code j k) (x : S i) :
    (Algebra.seq (leave f) b).run x = .done (.inr (f x)) :=
  Behavior.escape _ _

variable (p : Set (S i))

theorem total_next (f : S i → S j) (q : S i → Set (S j ⊕ E)) :
    TotalCorrectness (semantics S E).logic p (next f) q ↔ ∀ x ∈ p, Sum.inl (f x) ∈ q x := by
  rw [Interpretation.total_iff]
  exact forall₂_congr (fun _ _ => Behavior.all_done _ _ _ _)

theorem total_leave (f : S i → E) (q : S i → Set (S j ⊕ E)) :
    TotalCorrectness (semantics S E).logic p (leave (j := j) f) q ↔
      ∀ x ∈ p, Sum.inr (f x) ∈ q x := by
  rw [Interpretation.total_iff]
  exact forall₂_congr (fun _ _ => Behavior.all_done _ _ _ _)

theorem partial_leave_seq (f : S i → E) (b : (program S E).Code j k) (q : S i → Set (S k ⊕ E)) :
    PartialCorrectness (semantics S E).logic p (Algebra.seq (leave f) b) q ↔
      ∀ x ∈ p, Sum.inr (f x) ∈ q x := by
  change (∀ x ∈ p, ((Algebra.seq (leave f) b).run x).all False True _) ↔ _
  simp only [leave_seq, Behavior.all_done]

/-- No termination or safety premise about the unreachable sequel. -/
theorem total_leave_seq (f : S i → E) (b : (program S E).Code j k) (q : S i → Set (S k ⊕ E)) :
    TotalCorrectness (semantics S E).logic p (Algebra.seq (leave f) b) q ↔
      ∀ x ∈ p, Sum.inr (f x) ∈ q x := by
  rw [Interpretation.total_iff]
  change (∀ x ∈ p, ((Algebra.seq (leave f) b).run x).all False False _) ↔ _
  simp only [leave_seq, Behavior.all_done]

end Kernel

end Silmaril.Logic.Hoare.Fragment
