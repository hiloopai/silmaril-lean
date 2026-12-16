module

public import Silmaril.Logic.Hoare.Fragment.Kernel

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

namespace Kernel
universe u s

variable {I : Type u} {K : Type s}

/-- An exit selects an entry interface, hence the type of its arguments.
Distinct labels may enter blocks with the same state type. -/
abbrev Transfers (S : I → Type s) (dest : K → I) := Σ l, S (dest l)

variable {S : I → Type s} {E : Type s} {i j k : I} (dest : K → I)

/-- Connect each exit to a typed fragment. A handler may itself jump
or return through the new family `E`. This is one dispatch, with no
implicit loop or recursion. -/
def link (a : Kernel S (Transfers S dest) i j) (b : Kernel S E j k)
    (h : ∀ l, Kernel S E (dest l) k) : Kernel S E i k :=
  ⟨fun x => (a.run x).bindExit b.run (fun l => (h l).run)⟩

/-- Hold the original input fixed in the final postcondition at each
handler, including the normal continuation. -/
def beforeLink (b : Kernel S E j k) (h : ∀ l, Kernel S E (dest l) k)
    (f n : Prop) (Q : S i → Set (S k ⊕ E)) : S i → Set (S j ⊕ Transfers S dest) :=
  fun x => {z | Behavior.exitPost
    (fun y => (b.run y).all f n (fun w => w ∈ Q x))
    (fun l y => ((h l).run y).all f n (fun w => w ∈ Q x)) z}

/-- Keep the identity of the label and its argument when leaving. -/
def forward (l : K) : Kernel S (Transfers S dest) (dest l) k :=
  ⟨fun y => .done (.inr ⟨l, y⟩)⟩

theorem link_forward (a : (program S (Transfers S dest)).Code i j)
    (b : (program S (Transfers S dest)).Code j k) :
    link dest a b (forward dest) = Algebra.seq a b := rfl

variable (a : Kernel S (Transfers S dest) i j) (b : Kernel S E j k)
  (h : ∀ l, Kernel S E (dest l) k)

theorem link_next (x : S i) (y : S j) (e : a.run x = .done (.inl y)) :
    (link dest a b h).run x = b.run y := by
  dsimp only [link, Behavior.bindExit]
  rw [e, Behavior.done_bind]; rfl

theorem link_exit (x : S i) (l : K) (y : S (dest l)) (e : a.run x = .done (.inr ⟨l, y⟩)) :
    (link dest a b h).run x = (h l).run y := by
  dsimp only [link, Behavior.bindExit]
  rw [e, Behavior.done_bind]; rfl

end Kernel

end Silmaril.Logic.Hoare.Fragment
