module

public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Defs

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws

open Silmaril.Semantics.Brookes.Divergence

universe u v w x y

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x} {Y : A → Type y}

theorem map_pure {R : Type x} {S : Type y} (f : R → S) (x : R) :
    (Round.pure (Store := Store) x).map f = Round.pure (f x) := by
  change Round.mk _ = Round.mk _
  congr
  funext label next
  apply propext
  change (∃ v, (label = .silent ∧ v = x) ∧ f v = next) ↔ label = .silent ∧ next = f x
  grind

theorem indexed_silentReturn {next : (a : A) → Machine Store (Y a) B}
    {a : A} {y : Y a} {n : Nat} {b : B}
    (h : (next a).SilentReturn y n b) : (Machine.indexed next).SilentReturn ⟨a, y⟩ n b := by
  induction h with
  | done h => exact .done (by simp [Machine.indexed, h])
  | step h _ ih => exact .step (by simp [Machine.indexed, h, map_pure]) ih

theorem bind_silentReturn_right {V : Type y} {p : Machine Store X A}
    {q : Machine Store V B} {entry : A → V} {y : V} {b : B} {n : Nat}
    (h : q.SilentReturn y n b) : (p.bind q entry).SilentReturn (.inr y) n b := by
  induction h with
  | done h => exact .done (by simp [Machine.bind, h])
  | step h _ ih => exact .step (by simp [Machine.bind, h, map_pure]) ih

theorem bind_silentReturn {p : Machine Store X A} {next : (a : A) → Machine Store (Y a) B}
    {entry : (a : A) → Y a} {x : X} {a : A} {b : B} {n m : Nat}
    (hp : p.SilentReturn x n a) (hq : (next a).SilentReturn (entry a) m b) :
    (p.bind (Machine.indexed next) (fun a => ⟨a, entry a⟩)).SilentReturn (.inl x)
      (m + 1 + n) b := by
  induction hp with
  | done h =>
    exact .step (by simp [Machine.bind, h]) (bind_silentReturn_right (indexed_silentReturn hq))
  | step h _ ih =>
    exact .step (by simp [Machine.bind, h, map_pure]) (ih hq)

end Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws
