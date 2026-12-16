module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Paths

/-! Group a two-color path at each edge of the second color. -/

@[expose] public section
namespace SSA.HeapTest

variable {X : Type} {r s : Edges X} {x y z : X} {b c : Bool}

def either (r s : Edges X) : Edges X := fun x b y => r x b y ∨ s x b y

def chunk (r s : Edges X) : Edges X :=
  fun x b y => ∃ c d z, Walk r x c z ∧ s z d y ∧ b = (c || d)

theorem Walk.inner (p : Walk r x b y) : Walk (either r s) x b y :=
  p.expand (fun _ _ _ e => .single (.inl e))

theorem expandChunk (x : X) (b) (y : X) (p : chunk r s x b y) : Walk (either r s) x b y := by
  obtain ⟨_, _, _, q, h, rfl⟩ := p
  exact q.inner.append (.single (.inr h))

theorem Walk.group (p : Walk (either r s) x b y) :
    ∃ c d z, Walk (chunk r s) x c z ∧ Walk r z d y ∧ b = (c || d) := by
  induction p with
  | nil => exact ⟨_, _, _, .nil, .nil, rfl⟩
  | cons h _ ih =>
    obtain ⟨_, _, _, q, u, rfl⟩ := ih
    rcases h with h | h
    · cases q with
      | nil => exact ⟨_, _, _, .nil, .cons h u, rfl⟩
      | cons a v =>
        obtain ⟨_, _, _, i, j, rfl⟩ := a
        exact ⟨_, _, _, .cons ⟨_, _, _, .cons h i, j, rfl⟩ v, u, by simp only [Bool.or_assoc]⟩
    · exact ⟨_, _, _, .cons ⟨_, _, _, .nil, h, rfl⟩ q, u, (Bool.or_assoc ..).symm⟩

-- If a productive tail never reaches another outer edge, it is
-- already productive with inner edges alone.
private theorem cross (h : Recur (either r s) x) (no : ¬ Recur r x) :
    ∃ b y, chunk r s x b y ∧ Recur (either r s) y := by
  by_contra! hn
  apply no
  refine ⟨fun y => (∃ b, Walk r x b y) ∧ Recur (either r s) y, ⟨⟨_, .nil⟩, h⟩, ?_⟩
  rintro y ⟨⟨c, p⟩, i⟩
  obtain ⟨z, q, j⟩ := i.step
  obtain ⟨_, _, _, u, v, e⟩ := q.group
  cases u with
  | nil =>
    simp only [Bool.false_or] at e
    exact ⟨z, e ▸ v, ⟨_, p.append v⟩, j⟩
  | cons a t =>
    obtain ⟨_, _, _, f, g, _⟩ := a
    exact (hn _ _ ⟨_, _, _, p.append f, g, rfl⟩ (j.pre ((t.expand expandChunk).append v.inner))).elim

theorem recur_group (h : Recur (either r s) x) :
    (∃ b y, Walk (chunk r s) x b y ∧ Recur r y) ∨ Recur (chunk r s) x := by
  by_cases no : ∃ b y, Walk (chunk r s) x b y ∧ Recur r y
  · exact .inl no
  right
  refine ⟨fun y => (∃ b, Walk (chunk r s) x b y) ∧ Recur (either r s) y, ⟨⟨_, .nil⟩, h⟩, ?_⟩
  rintro y ⟨⟨c, p⟩, i⟩
  obtain ⟨z, q, j⟩ := i.step
  obtain ⟨a, b, k, u, v, e⟩ := q.group
  have nz : ¬ Recur r z := fun f => no ⟨_, k, p.append u, f.pre v⟩
  obtain ⟨_, w, ⟨d, t, _, f, g, _⟩, l⟩ := cross j nz
  have more : chunk r s k ((b || d) || t) w := ⟨_, _, _, v.append f, g, rfl⟩
  have path := u.append (.single more)
  have bit : (a || ((b || d) || t)) = true := by simp only [← Bool.or_assoc, ← e, Bool.true_or]
  exact ⟨w, bit ▸ path, ⟨_, p.append path⟩, l⟩

end SSA.HeapTest
