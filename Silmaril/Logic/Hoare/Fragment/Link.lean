module

public import Silmaril.Logic.Hoare.Fragment.Handlers
import Silmaril.Proofs.Logic.Hoare.Fragment.Handlers

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

namespace Kernel
universe u s
variable {I : Type u} {K H : Type s} {S : I → Type s} {E : Type s} {i j k o : I}
  (dest : K → I)

/-- Relink the normal continuation and every named handler. -/
theorem link_assoc (d : H → I) (a : Kernel S (Transfers S dest) i j)
    (b : Kernel S (Transfers S d) j k) (h : ∀ l, Kernel S (Transfers S d) (dest l) k)
    (c : Kernel S E k o) (g : ∀ l, Kernel S E (d l) o) :
    link d (link dest a b h) c g = link dest a (link d b c g) (fun l => link d (h l) c g) :=
  Proofs.link_assoc dest d a b h c g

variable (a : Kernel S (Transfers S dest) i j) (b : Kernel S E j k)
  (h : ∀ l, Kernel S E (dest l) k) (Q : S i → Set (S k ⊕ E))

theorem wlp_link :
    wlp (semantics S E).logic (link dest a b h) Q =
      wlp (semantics S (Transfers S dest)).logic a (beforeLink dest b h False True Q) :=
  Set.ext fun _ => Behavior.all_bindExit _ _ _ _ _ _

theorem wp_link :
    wp (semantics S E).logic (link dest a b h) Q =
      wp (semantics S (Transfers S dest)).logic a (beforeLink dest b h False False Q) :=
  Proofs.wp_link dest a b h Q

theorem partial_link_iff (p : Set (S i)) :
    PartialCorrectness (semantics S E).logic p (link dest a b h) Q ↔
      PartialCorrectness (semantics S (Transfers S dest)).logic p a
        (beforeLink dest b h False True Q) := by
  rw [partial_iff_le_wlp, partial_iff_le_wlp, wlp_link]

theorem total_link_iff (p : Set (S i)) :
    TotalCorrectness (semantics S E).logic p (link dest a b h) Q ↔
      TotalCorrectness (semantics S (Transfers S dest)).logic p a
        (beforeLink dest b h False False Q) := by
  rw [total_iff_le_wp, total_iff_le_wp, wp_link]

/-- Every reached handler must make progress. Unreached labels
need no such guarantee. -/
theorem must_link_iff (p : Set (S i)) :
    (semantics S E).logic.must p (link dest a b h) ↔
      (semantics S (Transfers S dest)).logic.must p a ∧
      (∀ x ∈ p, ∀ y, some (.returned (.inl y)) ∈ (a.run x).val.run → (b.run y).progress) ∧
      ∀ x ∈ p, ∀ l y, some (.returned (.inr ⟨l, y⟩)) ∈ (a.run x).val.run →
        ((h l).run y).progress :=
  Proofs.must_link_iff dest a b h p

end Kernel

end Silmaril.Logic.Hoare.Fragment
