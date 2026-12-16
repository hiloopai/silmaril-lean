module

public import Silmaril.Proofs.SSA.Conservativity.Iteration

/-! Return safety, totality and the read-only predicate in the test algebra. -/

@[expose] public section
namespace SSA.Conservativity.Counter.Answer

variable {α β : Type} {t r t' r' : Prop} {P P' E E' : α → Prop} {Q F : β → Prop}

def Good (t r : Prop) (P E : α → Prop) : Answer α → Prop
  | loop => ¬ t
  | mark => ¬ r
  | fault => False
  | out b x => P x ∧ (r → b = false ∧ E x)

abbrev Safe (P : α → Prop) := Good False False P (fun _ => False)

theorem Good.mono {x : Answer α} (h : Good t r P E x) (ht : t' → t) (hr : r' → r)
    (hp : ∀ a, P a → P' a) (he : ∀ a, r' → E a → E' a) : Good t' r' P' E' x := by
  cases x <;> simp only [Good] at * <;> grind

theorem Good.safe {x : Answer α} (h : Good t r P E x) : Safe P x :=
  h.mono False.elim False.elim (fun _ => id) (fun _ q => q.elim)

theorem Good.transfer {x : Answer α} (h : Good t r P E x) (k : Good t' r' P' E' x) :
    Good t r' P' E' x := by cases x <;> assumption

theorem Good.add {x : Answer α} (h : Good t r P E x) (b : Bool) (hb : r → b = false) :
    Good t r P E (Answer.add b x) := by
  cases x with
  | out => exact ⟨h.1, fun u => by rw [hb u]; exact h.2 u⟩
  | loop | mark | fault => exact h

theorem Good.then {x : Answer α} (h : Good t r P E x) {g : α → Answer β}
    (k : ∀ a, P a → Good t (E a) Q F (g a)) : Good t r Q F (x.thenDo g) := by
  cases x with
  | out b a =>
    exact ((k a h.1).mono id (fun u => (h.2 u).2) (fun _ => id)
      (fun _ _ => id)).add b (fun u => (h.2 u).1)
  | loop | mark | fault => exact h

theorem Safe.then {x : Answer α} (h : Safe P x) {g : α → Answer β}
    (k : ∀ a, P a → Safe Q (g a)) : Safe Q (x.thenDo g) := Good.then h k

theorem Good.iterate {f : α → Answer (β ⊕ α)}
    (h : ∀ a, P a → Good False (E a) (Sum.elim Q P) (Sum.elim F E) (f a))
    (a : α) (ha : P a) : Good False (E a) Q F (iter f a) := by
  unfold iter
  split
  · specialize h a ha
    cases e : f a <;> rw [e] at h
    case out b x =>
      cases x with
      | inl _ => exact h
      | inr _ =>
        cases b with
        | false => exact id
        | true => exact fun u => Bool.noConfusion (h.2 u).1
    all_goals exact h
  · obtain ⟨n, hn⟩ := reached f a
    rw [← hn]
    clear hn
    induction n generalizing a with
    | zero => exact id
    | succ n ih =>
      refine (h a ha).then fun x hx => ?_
      cases x with
      | inl b => exact ⟨hx, fun u => ⟨rfl, u⟩⟩
      | inr a => exact ih a hx

theorem Safe.iterate {f : α → Answer (β ⊕ α)}
    (h : ∀ a, P a → Safe (Sum.elim Q P) (f a)) (a : α) (ha : P a) : Safe Q (iter f a) :=
  Good.iterate (E := fun _ => False) (F := fun _ => False)
    (fun a p => (h a p).mono id id (fun _ => id) (fun _ q => q.elim)) a ha

theorem Safe.bind_congr {x : Answer α} (h : Safe P x) {f g : α → Answer β}
    (k : ∀ a, P a → f a = g a) : x.thenDo f = x.thenDo g := by
  cases x with
  | out b a => exact congrArg (add b) (k a h.1)
  | loop | mark | fault => rfl

theorem Safe.iter_congr {f g : α → Answer (β ⊕ α)}
    (h : ∀ a, P a → Safe (Sum.elim Q P) (f a)) (k : ∀ a, P a → f a = g a)
    (a : α) (ha : P a) : iter f a = iter g a := by
  unfold iter
  split
  · rw [k a ha]
  have eq (n : ℕ) (x : α) (hx : P x) : approx f n x = approx g n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [approx, approx, ← k x hx]
      refine (h x hx).bind_congr fun z hz => ?_
      cases z with
      | inl _ => rfl
      | inr y => exact ih y hz
  apply Below.antisymm
  · obtain ⟨n, e⟩ := reached f a
    rw [← e, eq n a ha]; exact bounded g n a
  · obtain ⟨n, e⟩ := reached g a
    rw [← e, ← eq n a ha]; exact bounded f n a

theorem unroll {δ : Type} (s : β → Answer δ) (f : α → Answer (β ⊕ α)) (a : α) :
    (iter f a).thenDo s = (f a).thenDo (Sum.elim s (fun x => (iter f x).thenDo s)) := by
  rw [iter_step f a, feed, assoc]
  congr 1
  funext x
  cases x <;> simp

end SSA.Conservativity.Counter.Answer
