module

public import Silmaril.Calculi.Forsp.Sharing.Spec

public section
namespace Silmaril.Calculi.Forsp.Sharing.Proofs

open Reference (Value State Prim)

theorem sealAddress (a : Arena) (t : Ticket) (base later : Nat)
    (h : t.block ≤ a.bases.size) :
    (a.seal base).address later t = a.address base t := by
  unfold Arena.address Arena.seal
  rcases Nat.lt_or_eq_of_le h with ht | ht
  · simp [Array.getElem?_push_lt ht, ht]
  · simp [ht]

theorem stackIff {vs : List Value} {ids : List Nat} {bound : Nat} {v : Value} :
    stackImage vs ids bound = some v ↔ StackImage vs ids bound v := by
  constructor
  · intro h
    induction vs generalizing ids bound v with
    | nil =>
      cases ids <;> simp [stackImage] at h
      subst v
      exact .nil
    | cons x xs ih =>
      cases ids with
      | nil => contradiction
      | cons i is =>
        simp [stackImage, Option.map_eq_some_iff] at h
        obtain ⟨⟨pos, lt⟩, tail, ht, rfl⟩ := h
        exact .cons pos lt (ih ht)
  · intro h
    induction h with
    | nil => rfl
    | cons hp hl _ ih => simp [stackImage, hp, hl, ih]

theorem envIff {es : Bindings} {ids : List Nat} {bound : Nat} {v : Value} :
    envImage es ids bound = some v ↔ EnvImage es ids bound v := by
  constructor
  · intro h
    induction es generalizing ids bound v with
    | nil =>
      cases ids <;> simp [envImage] at h
      subst v
      exact .nil
    | cons kv xs ih =>
      obtain ⟨x, y⟩ := kv
      cases ids with
      | nil => contradiction
      | cons i is =>
        simp [envImage, Option.map_eq_some_iff] at h
        obtain ⟨⟨pos, lt⟩, tail, ht, rfl⟩ := h
        exact .cons pos lt (ih ht)
  · intro h
    induction h with
    | nil => rfl
    | cons hp hl _ ih => simp [envImage, hp, hl, ih]

theorem reply (r : Roots) (p : Prim) (st : State) : Replies p st (handler r p st) := by
  unfold handler
  cases hi : image r p st with
  | none => exact .reference
  | some v =>
    have hl : st.world.fresh ≤ r.limit st := Nat.le_add_right ..
    cases p <;> first
      | contradiction
      | exact .stack hl (stackIff.mp hi)
      | exact .env hl (envIff.mp hi)

private theorem sealedMap (a : Arena) (ts : List Ticket) (base later : Nat)
    (h : ∀ t ∈ ts, t.block ≤ a.bases.size) :
    ts.map ((a.seal base).address later) = ts.map (a.address base) :=
  List.map_congr_left fun t ht => sealAddress a t base later (h t ht)

private theorem envSucc {es : Bindings} {ids : List Nat} {b : Nat} {v : Value}
    (h : EnvImage es ids b v) : EnvImage es ids (b + 1) v := by
  cases h with
  | nil => exact .nil
  | cons hp hl ht => exact .cons hp (Nat.lt_succ_of_lt hl) ht

theorem repeatEnv {r : Roots} {st : State} {v : Value}
    (h : image r .env st = some v) (issued : ∀ t ∈ r.env, t.block ≤ r.arena.bases.size) :
    image (r.afterPrim .env st) .env (reflected st v (r.limit st)).2 = some v := by
  change envImage st.env (r.env.map ((r.arena.seal st.world.fresh).address (r.limit st)))
    (r.limit st + 1) = some v
  rw [sealedMap _ _ _ _ issued]
  exact envIff.mpr (envSucc (envIff.mp h))

theorem repeatStack {r : Roots} {st : State} {v : Value}
    (h : image r .stack st = some v) (issued : ∀ t ∈ r.stack, t.block ≤ r.arena.bases.size)
    (pos : 0 < r.limit st) :
    image (r.afterPrim .stack st) .stack (reflected st v (r.limit st)).2 =
      some (.pair v v (r.limit st)) := by
  let a := r.arena.seal st.world.fresh
  change stackImage (v :: st.stack) ((a.next :: r.stack).map (a.address (r.limit st)))
    (r.limit st + 1) = _
  have hn : a.address (r.limit st) a.next = r.limit st := by
    simp [Arena.address, Arena.next, a, Arena.seal]
  rw [List.map_cons, hn, sealedMap _ _ _ _ issued]
  exact stackIff.mpr (.cons pos (Nat.lt_succ_self _) (stackIff.mp h))

private theorem nextAddress (r : Roots) (st : State) :
    r.arena.address st.world.fresh r.arena.next = r.limit st := by
  simp [Arena.address, Arena.next, Roots.limit]

theorem pushImage {r : Roots} {st : State} {v : Value}
    (h : image r .stack st = some v) (pos : 0 < r.limit st) (x : Value) :
    image r.push .stack { st with stack := x :: st.stack } =
      some (.pair x v (r.limit st)) := by
  change stackImage (x :: st.stack) ((r.arena.next :: r.stack).map
    (r.arena.address st.world.fresh)) (r.limit st + 1) = _
  rw [List.map_cons, nextAddress]
  exact stackIff.mpr (.cons pos (Nat.lt_succ_self _) (stackIff.mp h))

theorem bindImage {r : Roots} {st : State} {v : Value}
    (h : image r .env st = some v) (pos : 0 < r.limit st) (k : String) (x : Value) :
    image r.bind .env { st with env := (k, x) :: st.env } =
      some (.pair (.pair (.sym k) x (r.limit st)) v (r.limit st + 1)) := by
  change envImage ((k, x) :: st.env) ((r.arena.next :: r.env).map
    (r.arena.address st.world.fresh)) (r.limit st + 2) = _
  rw [List.map_cons, nextAddress]
  exact envIff.mpr (.cons pos (Nat.lt_succ_self _) (envIff.mp h))

private theorem stackRaise {vs : List Value} {ids : List Nat} {b b' : Nat} {v : Value}
    (h : StackImage vs ids b v) (hl : b ≤ b') : StackImage vs ids b' v := by
  cases h with
  | nil => exact .nil
  | cons hp ht tail => exact .cons hp (Nat.lt_of_lt_of_le ht hl) tail

private theorem rebuild {vs : List Value} {ids : List Nat} {b i : Nat} {x v : Value}
    (h : StackImage vs ids b (.pair x v i)) :
    i < b ∧ StackImage vs (b :: ids.drop 1) (b + 1) (.pair x v b) := by
  cases h with
  | cons hp ht tail =>
    exact ⟨ht, .cons (Nat.lt_trans hp ht) (Nat.lt_succ_self _) (stackRaise tail (Nat.le_of_lt ht))⟩

theorem repushImage {r : Roots} {st : State} {x v : Value} {i : Nat}
    (h : image r .stack st = some (.pair x v i)) :
    i < r.limit st ∧ image (r.drop 1).push .stack st = some (.pair x v (r.limit st)) := by
  obtain ⟨hl, hi⟩ := rebuild (stackIff.mp h)
  refine ⟨hl, ?_⟩
  change stackImage st.stack ((r.arena.next :: r.stack.drop 1).map
    (r.arena.address st.world.fresh)) (r.limit st + 1) = _
  rw [List.map_cons, nextAddress, List.map_drop]
  exact stackIff.mpr hi

end Silmaril.Calculi.Forsp.Sharing.Proofs
