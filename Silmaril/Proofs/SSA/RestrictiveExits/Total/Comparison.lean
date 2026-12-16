module

public import Silmaril.Proofs.SSA.RestrictiveExits.Comparison

/-! Compare *values* at returns requiring the original footprint.
A nonreturn or a return also allowed with less resource is hidden. -/

@[expose] public section
namespace SSA.TotalTest

open RestrictiveTest (Answer Weak eventual)
open RestrictiveTest.Answer
variable {α β W : Type} {w : W} {less : W → W → Prop} {P : W → α → Prop}
  {Q : W → β → Prop} {x y z : Answer α} {D E : α → Prop}

def Hidden (D : α → Prop) : Answer α → Prop
  | .out _ a => D a
  | _ => True

inductive Agrees (D : α → Prop) : Answer α → Answer α → Prop
  | eq (x : Answer α) : Agrees D x x
  | hidden {x y : Answer α} : Hidden D x → Hidden D y → Agrees D x y

theorem Agrees.symm (h : Agrees D x y) : Agrees D y x := by
  cases h with
  | eq => exact .eq _
  | hidden a b => exact .hidden b a

theorem Agrees.trans (h : Agrees D x y) (k : Agrees D y z) : Agrees D x z := by
  cases h with
  | eq => exact k
  | hidden a b =>
    cases k with
    | eq => exact .hidden a b
    | hidden _ c => exact .hidden a c

theorem Hidden.map (h : Hidden D x) (k : ∀ a, D a → E a) : Hidden E x := by
  cases x <;> first | exact trivial | exact k _ h

theorem Agrees.map (h : Agrees D x y) (k : ∀ a, D a → E a) : Agrees E x y := by
  cases h with
  | eq => exact .eq _
  | hidden a b => exact .hidden (a.map k) (b.map k)

theorem Hidden.add (h : Hidden D x) (b : Bool) : Hidden D (add b x) := by cases x <;> exact h

theorem Agrees.add (h : Agrees D x y) (b : Bool) : Agrees D (add b x) (add b y) := by
  cases h with
  | eq => exact .eq _
  | hidden c d => exact .hidden (c.add b) (d.add b)

theorem Agrees.prefix {D' : β → Prop} {f g : α → Answer β}
    (h : Safe D x) (k : ∀ a, D a → Agrees D' (f a) (g a)) :
    Agrees D' (x.thenDo f) (x.thenDo g) := by
  cases x with
  | out b a => exact (k a h.1).add b
  | loop | mark | fault => exact .eq _

theorem hidden_of_safe {v : W} (l : less v w) (h : Safe (P v) x) : Hidden (Weak less P w) x := by
  cases x <;> first | exact trivial | exact ⟨v, l, h.1⟩

theorem Hidden.bind {f : α → Answer β} (h : Hidden (Weak less P w) x)
    (k : ∀ v, less v w → ∀ a, P v a → Safe (Q v) (f a)) :
    Hidden (Weak less Q w) (x.thenDo f) := by
  cases x with
  | out b a =>
    obtain ⟨v, l, p⟩ := h
    exact (hidden_of_safe l (k v l a p)).add b
  | loop | mark | fault => exact trivial

structure Match (less : W → W → Prop) (P : W → α → Prop) (w : W) (x y : Answer α) : Prop where
  left : Safe (P w) x
  right : Safe (P w) y
  agrees : Agrees (Weak less P w) x y

theorem Match.symm (h : Match less P w x y) : Match less P w y x :=
  ⟨h.right, h.left, h.agrees.symm⟩

theorem Match.trans (h : Match less P w x y) (k : Match less P w y z) : Match less P w x z :=
  ⟨h.left, k.right, h.agrees.trans k.agrees⟩

theorem Match.bind (h : Match less P w x y) {f g : α → Answer β}
    (k : ∀ v, v = w ∨ less v w → ∀ a, P v a → Match less Q v (f a) (g a)) :
    Match less Q w (x.thenDo f) (y.thenDo g) := by
  have m := k w (.inl rfl)
  refine ⟨h.left.then (fun a u => (m a u).left), h.right.then (fun a u => (m a u).right), ?_⟩
  cases h.agrees with
  | eq => exact .prefix h.left (fun a u => (m a u).agrees)
  | hidden a b =>
    exact .hidden (a.bind fun v l x u => (k v (.inr l) x u).left)
      (b.bind fun v l x u => (k v (.inr l) x u).right)

theorem Match.iterate {f g : α → Answer (β ⊕ α)} {K : W → Prop}
    (down : ∀ {v w}, K w → less v w → K v)
    (h : ∀ v, K v → ∀ a, P v a → Match less (fun u => Sum.elim (Q u) (P u)) v (f a) (g a))
    (hw : K w) (a : α) (ha : P w a) : Match less Q w (iter f a) (iter g a) := by
  have step (n : ℕ) (v : W) (hv : K v) (a : α) (hp : P v a) :
      Match less Q v (approx f n a) (approx g n a) := by
    induction n generalizing v a with
    | zero => exact ⟨id, id, .eq _⟩
    | succ n ih =>
      refine (h v hv a hp).bind fun u l x hx => ?_
      cases x with
      | inl b => exact ⟨⟨hx, False.elim, False.elim⟩, ⟨hx, False.elim, False.elim⟩, .eq _⟩
      | inr y => exact ih u (l.elim (fun e => e.symm ▸ hv) (down hv)) y hx
  obtain ⟨n, hn⟩ := eventual f a
  obtain ⟨m, hm⟩ := eventual g a
  rw [← hn _ (le_max_left n m), ← hm _ (le_max_right n m)]
  exact step _ w hw a ha

end SSA.TotalTest
