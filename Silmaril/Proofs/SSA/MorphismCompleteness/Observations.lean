module

public import Silmaril.Proofs.SSA.MorphismCompleteness.Recurrence

/-! Neel Krishnaswami's C3. Unfolding, naturality and the diagonal for finite divergence witnesses. -/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

/-- Possible returns and the existence of a finite witness for divergence. -/
structure Obs (X : Type) where
  out : X → Prop
  marked : Prop

namespace Obs

variable {X Y Z : Type}

theorem ext {a b : Obs X} (h : ∀ x, a.out x ↔ b.out x) (m : a.marked ↔ b.marked) : a = b := by
  cases a; cases b
  congr 1
  · exact funext fun x => propext (h x)
  · exact propext m

def ret (x : X) : Obs X := ⟨(x = ·), False⟩

def bind (a : Obs X) (f : X → Obs Y) : Obs Y :=
  ⟨fun y => ∃ x, a.out x ∧ (f x).out y, a.marked ∨ ∃ x, a.out x ∧ (f x).marked⟩

@[simp] theorem ret_bind (x : X) (f : X → Obs Y) : (ret x).bind f = f x := by
  apply ext <;> simp [ret, bind]

@[simp] theorem bind_ret (a : Obs X) : a.bind ret = a := by
  apply ext <;> simp [ret, bind]

theorem assoc (a : Obs X) (f : X → Obs Y) (g : Y → Obs Z) :
    (a.bind f).bind g = a.bind (fun x => (f x).bind g) := by
  apply ext <;> simp only [bind] <;> grind

theorem bind_congr {a : Obs X} {f g : X → Obs Y}
    (h : ∀ x, a.out x → f x = g x) : a.bind f = a.bind g := by
  apply ext <;> simp only [bind] <;> grind

variable (f : X → Obs (Y ⊕ X)) (x : X)

def back (a b : X) : Prop := (f a).out (.inr b)

def iter : Obs Y :=
  ⟨fun y => ∃ a, Star (back f) x a ∧ (f a).out (.inl y), Regular (back f) (fun a => (f a).marked) x⟩

theorem unroll : iter f x = (f x).bind (Sum.elim ret (iter f)) := by
  apply ext
  · intro y
    constructor
    · rintro ⟨a, h, p⟩
      rcases h.cases_head with rfl | ⟨b, q, r⟩
      · exact ⟨.inl y, p, rfl⟩
      · exact ⟨.inr b, q, a, r, p⟩
    · rintro ⟨y'|b, h, p⟩
      · exact ⟨_, .refl, (show y' = y from p) ▸ h⟩
      · obtain ⟨a, r, q⟩ := p
        exact ⟨a, r.head h, q⟩
  · change Regular _ _ _ ↔ _
    rw [Regular.unroll]
    simp [bind, back, ret, iter, Sum.exists]

theorem star_inv {R : X → X → Prop} {I : X → Prop} {x y : X}
    (inv : ∀ a b, I a → R a b → I b) (hx : I x) (r : Star R x y) : I y := by
  induction r with
  | refl => exact hx
  | tail _ e ih => exact inv _ _ ih e

theorem iter_congr {f g : X → Obs (Y ⊕ X)} {I : X → Prop} {x : X}
    (inv : ∀ a b, I a → back f a b → I b) (eq : ∀ a, I a → f a = g a) (hx : I x) :
    iter f x = iter g x := by
  have move (f g : X → Obs (Y ⊕ X)) (inv : ∀ a b, I a → back f a b → I b)
      (eq : ∀ a, I a → f a = g a) :
      (∀ y, (iter f x).out y → (iter g x).out y) ∧ ((iter f x).marked → (iter g x).marked) := by
    have step (a b) (h : I a) (p : back f a b) : I b ∧ back g a b :=
      ⟨inv _ _ h p, by rwa [back, ← eq _ h]⟩
    constructor
    · rintro y ⟨a, r, h⟩
      have m : Star (back g) x a := by
        clear h
        induction r with
        | refl => exact .refl
        | tail r e ih => exact ih.tail (step _ _ (star_inv inv hx r) e).2
      exact ⟨a, m, by rwa [← eq _ (star_inv inv hx r)]⟩
    · exact Regular.restrict hx (fun a ha p => by rwa [← eq a ha]) step
  have a := move f g inv eq
  have b := move g f (fun u v h r => inv u v h (by rwa [back, eq u h])) (fun u h => (eq u h).symm)
  exact ext (fun y => ⟨a.1 y, b.1 y⟩) ⟨a.2, b.2⟩

/-- Naturality pushes an exit continuation inside each round. -/
def liftExit (g : Y → Obs Z) : Y ⊕ X → Obs (Z ⊕ X) :=
  Sum.elim (fun y => (g y).bind (fun z => ret (.inl z))) (fun a => ret (.inr a))

theorem natural (g : Y → Obs Z) :
    (iter f x).bind g = iter (fun a => (f a).bind (liftExit g)) x := by
  let t := fun a => (f a).bind (liftExit g)
  have step : back t = back f := by
    funext a b
    simp [back, t, bind, liftExit, ret, Sum.exists]
  have exit (a z) : (t a).out (.inl z) ↔ ∃ y, (f a).out (.inl y) ∧ (g y).out z := by
    simp [t, bind, liftExit, ret, Sum.exists]
  have localD (a) : (t a).marked ↔ (f a).marked ∨ ∃ y, (f a).out (.inl y) ∧ (g y).marked := by
    simp [t, bind, liftExit, ret, Sum.exists]
  change _ = iter t x
  apply ext
  · simp only [iter, bind, step, exit]
    grind
  · simp only [iter, bind, step, localD, Regular.split]
    grind

/-- Merge the two recursive ports on the diagonal. -/
def merge : (Y ⊕ X) ⊕ X → Obs (Y ⊕ X) := Sum.elim ret (fun a => ret (.inr a))

theorem diagonal (d : X → Obs ((Y ⊕ X) ⊕ X)) :
    iter (iter d) x = iter (fun a => (d a).bind merge) x := by
  let R := back d
  let S := fun a b => (d a).out (.inl (.inr b))
  let t := fun a => (d a).bind merge
  have step : back t = fun a b => R a b ∨ S a b := by
    funext a b
    simp [back, t, bind, merge, ret, Sum.exists, R, S, or_comm]
  have exit (a y) : (t a).out (.inl y) ↔ (d a).out (.inl (.inl y)) := by
    simp [t, bind, merge, ret, Sum.exists]
  have localD (a) : (t a).marked ↔ (d a).marked := by simp [t, bind, merge, ret, Sum.exists]
  change iter (iter d) x = iter t x
  apply ext
  · intro y
    simp only [iter, step, exit]
    let E := fun a b => R a b ∨ S a b
    have incl {a b} (p : Star R a b) : Star E a b := by
      induction p with
      | refl => exact .refl
      | tail _ e ih => exact ih.tail (.inl e)
    constructor
    · rintro ⟨a, p, b, q, r⟩
      have u : Star E x a := by
        clear q
        induction p with
        | refl => exact .refl
        | tail _ e ih =>
          obtain ⟨c, u, v⟩ := e
          exact (ih.trans (incl u)).tail (.inr v)
      exact ⟨b, u.trans (incl q), r⟩
    · rintro ⟨b, p, r⟩
      have split : ∃ a, Star (back (iter d)) x a ∧ Star R a b := by
        clear r
        induction p with
        | refl => exact ⟨x, .refl, .refl⟩
        | tail _ e ih =>
          obtain ⟨a, h, q⟩ := ih
          cases e with
          | inl e => exact ⟨a, h, q.tail e⟩
          | inr e => exact ⟨_, h.tail ⟨_, q, e⟩, .refl⟩
      obtain ⟨a, u, v⟩ := split
      exact ⟨a, u, b, v, r⟩
  · simp only [iter, step, localD]
    exact Regular.diagonal

end Obs
end Silmaril.SSA.MorphismCompleteness.Counter.Proofs
