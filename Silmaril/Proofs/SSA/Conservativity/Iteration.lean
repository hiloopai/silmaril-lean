module

public import Silmaril.SSA.Conservativity.Defs

/-!
An auxiliary iteration for testing admissibility of uniformity. Normal
returns remember a single bit. On a subsingleton carrier, feedback
immediately returns to the same point, so we can mark a productive cycle.
Elsewhere use ordinary least iteration. Both choices obey diagonal and
parameter naturality. No execution semantics is asserted for the marker.
-/

@[expose] public section
namespace SSA.Conservativity.Counter

inductive Answer (α : Type)
  | loop
  | mark
  | fault
  | out (tick : Bool) (a : α)

namespace Answer

variable {α β δ : Type}

def add (b : Bool) : Answer α → Answer α
  | loop => loop
  | mark => mark
  | fault => fault
  | out c a => out (b || c) a

def ret (a : α) : Answer α := out false a

def thenDo (r : Answer α) (f : α → Answer β) : Answer β :=
  match r with
  | loop => loop
  | mark => mark
  | fault => fault
  | out b a => add b (f a)

@[simp] theorem add_false (r : Answer α) : add false r = r := by cases r <;> rfl

@[simp] theorem add_add (b c : Bool) (r : Answer α) :
    add b (add c r) = add (b || c) r := by cases r <;> simp [add, Bool.or_assoc]

@[simp] theorem then_ret (r : Answer α) : r.thenDo ret = r := by
  cases r <;> simp [thenDo, ret, add]

@[simp] theorem ret_then (a : α) (f : α → Answer β) : (ret a).thenDo f = f a :=
  add_false _

@[simp] theorem then_add (b : Bool) (r : Answer α) (f : α → Answer β) :
    (add b r).thenDo f = add b (r.thenDo f) := by
  cases r <;> first | rfl | exact (add_add _ _ _).symm

theorem assoc (r : Answer α) (f : α → Answer β) (g : β → Answer δ) :
    (r.thenDo f).thenDo g = r.thenDo (fun a => (f a).thenDo g) := by
  cases r <;> first | rfl | exact then_add _ _ _

def feed (r : Answer (β ⊕ α)) (g : α → Answer β) : Answer β :=
  r.thenDo (Sum.elim ret g)

def approx (f : α → Answer (β ⊕ α)) : ℕ → α → Answer β
  | 0, _ => loop
  | n+1, a => feed (f a) (approx f n)

def Below (u v : Answer α) : Prop := u = loop ∨ u = v

theorem Below.antisymm {u v : Answer α} (h : Below u v) (k : Below v u) : u = v := by
  unfold Below at h k
  grind

theorem Below.add {u v : Answer α} (h : Below u v) (b : Bool) : Below (add b u) (add b v) :=
  h.elim (fun e => .inl (by rw [e]; rfl)) (fun e => .inr (by rw [e]))

theorem Below.bind {u v : Answer α} (h : Below u v) (f : α → Answer β) :
    Below (u.thenDo f) (v.thenDo f) :=
  h.elim (fun e => .inl (by rw [e]; rfl)) (fun e => .inr (by rw [e]))

theorem below_then (r : Answer α) {f g : α → Answer β} (h : ∀ a, Below (f a) (g a)) :
    Below (r.thenDo f) (r.thenDo g) := by
  cases r with
  | out b a => exact (h a).add b
  | loop | mark | fault => exact .inr rfl

theorem below_feed (r : Answer (β ⊕ α)) {u v : α → Answer β}
    (h : ∀ a, Below (u a) (v a)) : Below (feed r u) (feed r v) :=
  below_then r fun a => by cases a with
    | inl _ => exact .inr rfl
    | inr x => exact h x

theorem increasing (f : α → Answer (β ⊕ α)) (a : α) {n m : ℕ} (h : n ≤ m) :
    Below (approx f n a) (approx f m a) := by
  induction n generalizing a m with
  | zero => exact .inl rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact below_feed _ (fun x => ih x (by omega))

open Classical in
noncomputable def limit (f : α → Answer (β ⊕ α)) (a : α) : Answer β :=
  if h : ∃ n, approx f n a ≠ loop then approx f h.choose a else loop

theorem reached (f : α → Answer (β ⊕ α)) (a : α) : ∃ n, approx f n a = limit f a := by
  unfold limit
  split
  · exact ⟨_, rfl⟩
  · exact ⟨0, rfl⟩

theorem bounded (f : α → Answer (β ⊕ α)) (n : ℕ) (a : α) :
    Below (approx f n a) (limit f a) := by
  by_cases h : approx f n a = loop
  · exact .inl h
  have p : ∃ m, approx f m a ≠ loop := ⟨n, h⟩
  rw [limit, dite_eq_left p]
  cases le_total n p.choose with
  | inl le => exact increasing f a le
  | inr le => exact .inr ((increasing f a le).resolve_left p.choose_spec).symm

theorem limit_step (f : α → Answer (β ⊕ α)) (a : α) :
    limit f a = feed (f a) (limit f) := by
  apply Below.antisymm
  · obtain ⟨n, hn⟩ := reached f a
    rw [← hn]
    cases n with
    | zero => exact .inl rfl
    | succ n => exact below_feed _ (bounded f n)
  · have h (n) := bounded f (n+1) a
    simp only [approx] at h
    cases e : f a with
    | loop | mark | fault => rw [e] at h; exact h 0
    | out b x =>
      rw [e] at h
      cases x with
      | inl x => exact h 0
      | inr x =>
        obtain ⟨n, hn⟩ := reached f x
        change Below (add b (limit f x)) _
        rw [← hn]
        exact h n

theorem least (f : α → Answer (β ⊕ α)) (g : α → Answer β)
    (h : ∀ a, Below (feed (f a) g) (g a)) (a : α) : Below (limit f a) (g a) := by
  obtain ⟨n, hn⟩ := reached f a
  rw [← hn]
  clear hn
  induction n generalizing a with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [approx]
    exact (below_feed (f a) ih).elim Or.inl fun e => e ▸ h a

def single : Answer (β ⊕ α) → Answer β
  | loop => loop
  | mark => mark
  | fault => fault
  | out b (.inl x) => out b x
  | out b (.inr _) => if b then mark else loop

open Classical in
noncomputable def iter (f : α → Answer (β ⊕ α)) (a : α) : Answer β :=
  if Subsingleton α then single (f a) else limit f a

theorem iter_step (f : α → Answer (β ⊕ α)) (a : α) :
    iter f a = feed (f a) (iter f) := by
  by_cases h : Subsingleton α
  · cases e : f a with
    | loop | mark | fault => simp [iter, h, e, single, feed, thenDo]
    | out b x =>
      cases x with
      | inl x => simp [iter, h, e, single, feed, thenDo, ret, add]
      | inr x =>
        have := h.elim x a
        subst x
        cases b <;> simp [iter, h, e, single, feed, thenDo, add]
  · have he : iter f = limit f := funext fun _ => ite_eq_right h
    rw [he, limit_step]

def mapLeft (g : β → Answer δ) : β ⊕ α → Answer (δ ⊕ α) :=
  Sum.elim (fun x => (g x).thenDo (ret ∘ Sum.inl)) (ret ∘ Sum.inr)

theorem feed_map (r : Answer (β ⊕ α)) (g : β → Answer δ) (v : α → Answer β) :
    feed (r.thenDo (mapLeft g)) (fun a => (v a).thenDo g) = (feed r v).thenDo g := by
  simp only [feed, assoc]
  congr 1
  funext x
  cases x <;> simp [mapLeft, assoc, Function.comp_def]

theorem natural (f : α → Answer (β ⊕ α)) (g : β → Answer δ) (a : α) :
    iter (fun x => (f x).thenDo (mapLeft g)) a = (iter f a).thenDo g := by
  unfold iter
  split
  · dsimp only
    cases f a with
    | loop | mark | fault => rfl
    | out b x =>
      cases x with
      | inl x => cases e : g x <;> simp [single, thenDo, add, ret, mapLeft, e]
      | inr x => cases b <;> rfl
  · let F := fun x => (f x).thenDo (mapLeft g)
    have step (n : ℕ) (x : α) : approx F n x = (approx f n x).thenDo g := by
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
        rw [approx, approx, funext ih]
        exact feed_map _ _ _
    apply Below.antisymm
    · obtain ⟨n, e⟩ := reached F a
      rw [← e, step]
      exact (bounded f n a).bind g
    · obtain ⟨n, e⟩ := reached f a
      rw [← e, ← step]
      exact bounded F n a

def collapse : (β ⊕ α) ⊕ α → Answer (β ⊕ α) := Sum.elim ret (ret ∘ Sum.inr)

theorem feed_collapse (r : Answer ((β ⊕ α) ⊕ α)) (g : α → Answer β) :
    feed (r.thenDo collapse) g = r.thenDo (Sum.elim (Sum.elim ret g) g) := by
  simp only [feed, assoc]
  congr 1
  funext x
  cases x <;> simp [collapse]

theorem diagonal (f : α → Answer ((β ⊕ α) ⊕ α)) (a : α) :
    iter (iter f) a = iter (fun x => (f x).thenDo collapse) a := by
  by_cases h : Subsingleton α
  · simp only [iter, ite_eq_left h]
    cases f a with
    | loop | mark | fault => rfl
    | out b x =>
      rcases x with ((x|x)|x) <;> cases b <;> rfl
  have eqLimit {χ : Type} (F : α → Answer (χ ⊕ α)) : iter F = limit F :=
    funext fun _ => ite_eq_right h
  let F := fun x => (f x).thenDo collapse
  let lhs := iter (iter f)
  let rhs := iter F
  have unfoldInner (g : α → Answer β) (x : α) :
      feed (iter f x) g = (f x).thenDo (Sum.elim (Sum.elim ret g) (fun y => feed (iter f y) g)) := by
    rw [iter_step f x]
    simp only [feed, assoc]
    congr 1
    funext z
    cases z <;> simp
  apply Below.antisymm
  · rw [eqLimit (iter f)]
    refine least _ rhs (fun x => ?_) a
    unfold feed
    rw [← natural, eqLimit]
    refine least _ rhs (fun y => .inr ?_) x
    change _ = iter F y
    rw [iter_step F y, feed_collapse]
    simp only [feed, assoc]
    congr 1
    funext z
    cases z <;> simp [mapLeft, Function.comp_def, assoc, rhs]
  · rw [eqLimit F]
    refine least F lhs (fun x => .inr ?_) a
    rw [feed_collapse]
    have e : lhs = fun y => feed (iter f y) lhs := funext (iter_step (iter f))
    exact (congrArg (fun k => (f x).thenDo (Sum.elim (Sum.elim ret lhs) k)) e).trans
      ((unfoldInner lhs x).symm.trans (congrFun e x).symm)

end Answer
end SSA.Conservativity.Counter
