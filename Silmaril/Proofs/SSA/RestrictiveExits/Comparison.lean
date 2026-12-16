module

public import Silmaril.Proofs.SSA.RestrictiveExits.Invariant

@[expose] public section
namespace SSA.RestrictiveTest

open Answer
variable {α β W : Type} {w : W} {less : W → W → Prop} {P : W → α → Prop}
  {Q : W → β → Prop} {x y z : Answer α}

/-- Bits may disagree at a return only if the exit admits strictly less
resource too. All other components of the two answers must be identical. -/
inductive Agrees (D : α → Prop) : Answer α → Answer α → Prop
  | eq (x : Answer α) : Agrees D x x
  | hides {a} (h : D a) (b c) : Agrees D (.out b a) (.out c a)

variable {D E : α → Prop}

theorem Agrees.symm (h : Agrees D x y) : Agrees D y x := by
  cases h with
  | eq => exact .eq _
  | hides u b c => exact .hides u c b

theorem Agrees.trans (h : Agrees D x y) (k : Agrees D y z) : Agrees D x z := by
  cases h with
  | eq => exact k
  | hides u b c =>
    cases k with
    | eq => exact .hides u b c
    | hides => exact .hides u _ _

theorem Agrees.map (h : Agrees D x y) (k : ∀ a, D a → E a) : Agrees E x y := by
  cases h with
  | eq => exact .eq _
  | hides u => exact .hides (k _ u) _ _

theorem Agrees.add (h : Agrees D x y) (b : Bool) : Agrees D (add b x) (add b y) := by
  cases h with
  | eq => exact .eq _
  | hides u => exact .hides u _ _

theorem Agrees.transfer {t r t' r' : Prop} {A A' B B' : α → Prop} (e : Agrees D x y)
    (h : Good t r A B x) (k : Good t' r' A' B' y) : Good t r' A' B' x := by
  cases e with
  | eq => cases x <;> first | assumption | exact ⟨k.1, h.2.1, k.2.2⟩
  | hides => exact ⟨k.1, h.2.1, k.2.2⟩

theorem Agrees.safe (e : Agrees D x y) (h : Safe E x) : Safe E y := by
  cases e with
  | eq => exact h
  | hides => exact ⟨h.1, False.elim, False.elim⟩

theorem Agrees.prefix {D' : β → Prop} {f g : α → Answer β}
    (h : Safe D x) (k : ∀ a, D a → Agrees D' (f a) (g a)) :
    Agrees D' (x.thenDo f) (x.thenDo g) := by
  cases x with
  | out b a => exact (k a h.1).add b
  | loop | mark | fault => exact .eq _

def Weak (less : W → W → Prop) (P : W → α → Prop) (w : W) (a : α) : Prop :=
  ∃ v, less v w ∧ P v a

def Match (less : W → W → Prop) (P : W → α → Prop) (w : W) (x y : Answer α) :=
  Safe (P w) x ∧ Agrees (Weak less P w) x y

theorem Match.symm (h : Match less P w x y) : Match less P w y x :=
  ⟨h.2.safe h.1, h.2.symm⟩

theorem Match.trans (h : Match less P w x y) (k : Match less P w y z) : Match less P w x z :=
  ⟨h.1, h.2.trans k.2⟩

theorem bits (b c : Bool) (h : Safe (P w) x)
    (k : b ≠ c → ∃ v, less v w ∧ Safe (P v) x) :
    Match less P w (add b x) (add c x) := by
  refine ⟨h.add b False.elim, ?_⟩
  by_cases e : b = c
  · subst c; exact .eq _
  obtain ⟨v, hv, hs⟩ := k e
  cases x with
  | out => exact .hides ⟨v, hv, hs.1⟩ _ _
  | loop | mark | fault => exact .eq _

theorem Match.add (h : Match less P w x y) (b : Bool) : Match less P w (add b x) (add b y) :=
  ⟨h.1.add b False.elim, h.2.add b⟩

theorem Match.bind (h : Match less P w x y) {f g : α → Answer β}
    (k : ∀ v a, P v a → Match less Q v (f a) (g a)) :
    Match less Q w (x.thenDo f) (y.thenDo g) := by
  obtain ⟨hs, he⟩ := h
  cases he with
  | eq => exact ⟨hs.then (fun a u => (k w a u).1), .prefix hs (fun a u => (k w a u).2)⟩
  | @hides a h b c =>
    obtain ⟨v, hv, hp⟩ := h
    have e := k w a hs.1
    exact (bits b c e.1 fun _ => ⟨v, hv, (k v a hp).1⟩).trans (e.add c)

theorem eventual (f : α → Answer (β ⊕ α)) (a : α) :
    ∃ n, ∀ m, n ≤ m → approx f m a = iter f a := by
  obtain ⟨n, hn⟩ := reached f a
  refine ⟨n, fun m k => Below.antisymm (bounded f m a) ?_⟩
  rw [← hn]
  exact increasing f a k

theorem Match.iterate {f g : α → Answer (β ⊕ α)}
    (h : ∀ v a, P v a → Match less (fun u => Sum.elim (Q u) (P u)) v (f a) (g a))
    (a : α) (ha : P w a) : Match less Q w (iter f a) (iter g a) := by
  have step (n : ℕ) (v : W) (a : α) (hp : P v a) : Match less Q v (approx f n a) (approx g n a) := by
    induction n generalizing v a with
    | zero => exact ⟨id, .eq _⟩
    | succ n ih =>
      refine (h v a hp).bind fun u x hx => ?_
      cases x with
      | inl b => exact ⟨⟨hx, False.elim, False.elim⟩, .eq _⟩
      | inr y => exact ih u y hx
  obtain ⟨n, hn⟩ := eventual f a
  obtain ⟨m, hm⟩ := eventual g a
  rw [← hn _ (le_max_left n m), ← hm _ (le_max_right n m)]
  exact step _ w a ha

end SSA.RestrictiveTest
