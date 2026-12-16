module

public import Silmaril.Logic.Hoare.Fragment.Handlers

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

namespace Proofs

open Kernel
universe u s
variable {I : Type u} {K H : Type s} {S : I → Type s} {E : Type s} {i j k o : I}
  (dest : K → I)

theorem link_assoc (d : H → I) (a : Kernel S (Transfers S dest) i j)
    (b : Kernel S (Transfers S d) j k) (h : ∀ l, Kernel S (Transfers S d) (dest l) k)
    (c : Kernel S E k o) (g : ∀ l, Kernel S E (d l) o) :
    link d (link dest a b h) c g = link dest a (link d b c g) (fun l => link d (h l) c g) := by
  apply congrArg Kernel.mk
  funext x
  dsimp only [link, Behavior.bindExit]
  rw [Behavior.bind_assoc]
  exact congrArg (a.run x).bind (funext fun y => by cases y <;> rfl)

variable (a : Kernel S (Transfers S dest) i j) (b : Kernel S E j k)
    (h : ∀ l, Kernel S E (dest l) k) (Q : S i → Set (S k ⊕ E))

theorem wp_link :
    wp (semantics S E).logic (link dest a b h) Q =
      wp (semantics S (Transfers S dest)).logic a (beforeLink dest b h False False Q) := by
  apply Set.ext
  intro x
  change ((link dest a b h).run x).liberal _ ∧ ((link dest a b h).run x).progress ↔
    (a.run x).liberal _ ∧ (a.run x).progress
  rw [← Behavior.total_iff, ← Behavior.total_iff]
  exact Behavior.all_bindExit _ _ _ _ _ _

theorem must_link_iff (p : Set (S i)) :
    (semantics S E).logic.must p (link dest a b h) ↔
      (semantics S (Transfers S dest)).logic.must p a ∧
      (∀ x ∈ p, ∀ y, some (.returned (.inl y)) ∈ (a.run x).val.run → (b.run y).progress) ∧
      ∀ x ∈ p, ∀ l y, some (.returned (.inr ⟨l, y⟩)) ∈ (a.run x).val.run →
        ((h l).run y).progress := by
  have e (x : S i) := Behavior.all_bindExit (a.run x) b.run (fun l => (h l).run)
    True False (fun _ => True)
  constructor
  · intro hg
    have hx (x) (hxp : x ∈ p) := (e x).1 (hg x hxp)
    exact ⟨fun x hxp => Behavior.all_mono _ _ _ (fun _ _ => trivial) (hx x hxp),
      fun x hxp y hy => hx x hxp _ hy, fun x hxp l y hy => hx x hxp _ hy⟩
  · rintro ⟨ha, hb, hh⟩ x hx
    apply (e x).2
    rintro (_ | ((y | ⟨l, y⟩) | _)) hz
    · exact ha x hx _ hz
    · exact hb x hx y hz
    · exact hh x hx l y hz
    · trivial

end Proofs
end Silmaril.Logic.Hoare.Fragment
