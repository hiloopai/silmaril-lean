module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Defs

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Proofs

variable {S T U Q A : Type} {f : Transition S Q A} {g : Transition T Q A}
  {k : Transition U Q A} {R : S → T → Prop} {R' : T → U → Prop}

theorem run_append {s t : S} {qs qs' : List Q} {as : List A} :
    Run f s (qs ++ qs') t as ↔
      ∃ u xs ys, Run f s qs u xs ∧ Run f u qs' t ys ∧ as = xs ++ ys := by
  constructor
  · intro h
    induction qs generalizing s as with
    | nil => exact ⟨_, [], _, .nil s, h, rfl⟩
    | cons q qs ih =>
      cases h with
      | cons h tail =>
        obtain ⟨u, xs, ys, hx, hy, rfl⟩ := ih tail
        exact ⟨u, _ :: xs, ys, .cons h hx, hy, rfl⟩
  · rintro ⟨_, _, _, head, tail, rfl⟩
    induction head with
    | nil => exact tail
    | cons h _ ih => exact .cons h (ih tail)

theorem run_forward
    (h : ∀ {s t q s' a}, R s t → f s q s' a → ∃ t', g t q t' a ∧ R s' t')
    {s t qs s' as} (hr : R s t) (run : Run f s qs s' as) :
    ∃ t', Run g t qs t' as ∧ R s' t' := by
  induction run generalizing t with
  | nil => exact ⟨_, .nil _, hr⟩
  | cons head _ ih =>
    obtain ⟨_, step, inv⟩ := h hr head
    obtain ⟨_, rest, last⟩ := ih inv
    exact ⟨_, .cons step rest, last⟩

theorem comp (h : Exact f g R) (h' : Exact g k R') :
    Exact f k (fun s u => ∃ t, R s t ∧ R' t u) := by
  constructor
  · rintro s u q s' a ⟨t, hr, hr'⟩ step
    obtain ⟨_, middle, next⟩ := h.forward hr step
    obtain ⟨_, last, next'⟩ := h'.forward hr' middle
    exact ⟨_, last, _, next, next'⟩
  · rintro s u q u' a ⟨t, hr, hr'⟩ step
    obtain ⟨_, middle, next'⟩ := h'.backward hr' step
    obtain ⟨_, first, next⟩ := h.backward hr middle
    exact ⟨_, first, _, next, next'⟩

theorem of_forward
    (total : ∀ {s t}, R s t → ∀ q, ∃ s' a, f s q s' a)
    (forth : ∀ {s t q s' a}, R s t → f s q s' a → ∃ t', g t q t' a ∧ R s' t')
    (unique : ∀ {t q u v a b}, g t q u a → g t q v b → u = v ∧ a = b) :
    Exact f g R := by
  refine ⟨forth, ?_⟩
  intro s t q t' a hr h
  obtain ⟨s', b, hb⟩ := total hr q
  obtain ⟨_, step, post⟩ := forth hr hb
  obtain ⟨rfl, rfl⟩ := unique step h
  exact ⟨s', hb, post⟩

theorem observes_iff (h : Exact f g R) {s t q a} (hr : R s t)
    {L : S → Prop} {M : T → Prop} (matchPost : ∀ {x y}, R x y → (L x ↔ M y)) :
    (∃ x, f s q x a ∧ L x) ↔ (∃ y, g t q y a ∧ M y) := by
  constructor
  · rintro ⟨_, step, post⟩
    obtain ⟨_, step', next⟩ := h.forward hr step
    exact ⟨_, step', (matchPost next).mp post⟩
  · rintro ⟨_, step, post⟩
    obtain ⟨_, step', next⟩ := h.backward hr step
    exact ⟨_, step', (matchPost next).mpr post⟩

theorem run_unique (single : ∀ {s q t u a b}, f s q t a → f s q u b → t = u ∧ a = b)
    {s t u qs as bs} (l : Run f s qs t as) (r : Run f s qs u bs) : t = u ∧ as = bs := by
  induction l generalizing u bs with
  | nil => cases r; exact ⟨rfl, rfl⟩
  | cons a _ ih =>
    cases r with
    | cons b rest =>
      obtain ⟨rfl, rfl⟩ := single a b
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

theorem run_map {B : Type} (encode : B → Q) {s t : S} {qs : List B} {as : List A} :
    Run (fun s q => f s (encode q)) s qs t as ↔ Run f s (qs.map encode) t as := by
  induction qs generalizing s as with
  | nil => constructor <;> intro h <;> cases h <;> exact .nil _
  | cons q qs ih =>
    constructor
    · intro h
      cases h with | cons head rest => exact .cons head (ih.mp rest)
    · intro h
      cases h with | cons head rest => exact .cons head (ih.mpr rest)

end Silmaril.Wasm.Execution.ForthEngine.Session.Proofs
