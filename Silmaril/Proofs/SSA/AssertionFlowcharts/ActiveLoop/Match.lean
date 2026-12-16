module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Dagger

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

variable {Act X Y Z : Type} {R : Act → Type} {p : Selector R}
    {c : X → Tree R (Y ⊕ X)} {d : Z → Tree R (Y ⊕ Z)}
    {rel : X → ℕ → Z → ℕ → Prop}

/-- A bisimulation of selected rounds whose clocks preserve boundedness
in both directions. Unlike an ordinary simulation this can distinguish
infinitely many action nodes from an infinite sequence of silent jumps. -/
structure Matches (p : Selector R) (c : X → Tree R (Y ⊕ X)) (d : Z → Tree R (Y ⊕ Z))
    (rel : X → ℕ → Z → ℕ → Prop) : Prop where
  exits : ∀ {x i z j}, rel x i z j → ∀ y k,
    Path p (c x) i (some (.inl y)) k ↔ Path p (d z) j (some (.inl y)) k
  stops : ∀ {x i z j}, rel x i z j → (Stops p (c x) i ↔ Stops p (d z) j)
  forth : ∀ {x i z j}, rel x i z j → ∀ {a k}, Path p (c x) i (some (.inr a)) k →
    ∃ b l, rel a k b l ∧ Path p (d z) j (some (.inr b)) l
  back : ∀ {x i z j}, rel x i z j → ∀ {b l}, Path p (d z) j (some (.inr b)) l →
    ∃ a k, rel a k b l ∧ Path p (c x) i (some (.inr a)) k
  upper : ∀ n, ∃ m, ∀ x i z j, rel x i z j → i ≤ n → j ≤ m
  lower : ∀ n, ∃ m, ∀ x i z j, rel x i z j → j ≤ n → i ≤ m

theorem Matches.symm (h : Matches p c d rel) : Matches p d c (fun z j x i => rel x i z j) := by
  refine ⟨fun r y k => (h.exits r y k).symm, fun r => (h.stops r).symm,
    fun r _ _ q => h.back r q, fun r _ _ q => h.forth r q, ?_, ?_⟩
  · intro n; obtain ⟨m, b⟩ := h.lower n; exact ⟨m, fun z j x i => b x i z j⟩
  · intro n; obtain ⟨m, b⟩ := h.upper n; exact ⟨m, fun z j x i => b x i z j⟩

variable {x a : X} {z : Z} {i j k : ℕ}

theorem Matches.reach (h : Matches p c d rel) (hr : rel x i z j) (r : Reach p c x i a k) :
    ∃ b l, rel a k b l ∧ Reach p d z j b l := by
  induction r generalizing z j with
  | refl => exact ⟨z, j, hr, .refl ..⟩
  | step q _ ih =>
    obtain ⟨_, _, hr', q'⟩ := h.forth hr q
    obtain ⟨b, l, hr'', tail⟩ := ih hr'
    exact ⟨b, l, hr'', .step q' tail⟩

theorem Matches.returned (h : Matches p c d rel) (hr : rel x i z j) {y : Y}
    (q : Path p (Tree.dagger c x) i (some y) k) : Path p (Tree.dagger d z) j (some y) k := by
  obtain ⟨_, _, r, tail⟩ := loop_exits.mp q
  obtain ⟨b, l, hr', r'⟩ := h.reach hr r
  exact loop_exits.mpr ⟨b, l, r', (h.exits hr' y k).mp tail⟩

theorem Matches.stopped (h : Matches p c d rel) (hr : rel x i z j)
    (q : Stops p (Tree.dagger c x) i) : Stops p (Tree.dagger d z) j := by
  obtain ⟨active, n, bound⟩ := loop_stops.mp q
  obtain ⟨m, upper⟩ := h.upper n
  refine loop_stops.mpr ⟨?_, m, ?_⟩
  · intro b l r
    obtain ⟨a, k, hr', r'⟩ := h.symm.reach hr r
    rcases active a k r' with dry | ⟨_, _, back⟩
    · exact .inl ((h.stops hr').mp dry)
    · obtain ⟨_, _, _, back'⟩ := h.forth hr' back
      exact .inr ⟨_, _, back'⟩
  · intro b l r
    obtain ⟨a, k, hr', r'⟩ := h.symm.reach hr r
    exact upper _ _ _ _ hr' (bound _ _ r')

variable {P : X → ℕ → Prop}
    (inv : ∀ x i x' j, P x i → Path p (c x) i (some (.inr x')) j → P x' j)

include inv in
theorem loop_congr {e : X → Tree R (Y ⊕ X)} (eq : ∀ x i, P x i → Same p (c x) (e x) i)
    (hp : P x i) : Same p (Tree.dagger c x) (Tree.dagger e x) i := by
  let link := fun x (i : ℕ) z j => P x i ∧ x = z ∧ i = j
  have h : Matches p c e link := by
    constructor
    · rintro _ _ _ _ ⟨h, rfl, rfl⟩ y k; exact (eq _ _ h).exits (.inl y) k
    · rintro _ _ _ _ ⟨h, rfl, rfl⟩; exact (eq _ _ h).stops
    · rintro _ _ _ _ ⟨h, rfl, rfl⟩ a k q
      exact ⟨a, k, ⟨inv _ _ _ _ h q, rfl, rfl⟩, ((eq _ _ h).exits ..).mp q⟩
    · rintro _ _ _ _ ⟨h, rfl, rfl⟩ b l q
      have q' := ((eq _ _ h).exits ..).mpr q
      exact ⟨b, l, ⟨inv _ _ _ _ h q', rfl, rfl⟩, q'⟩
    · exact fun n => ⟨n, fun _ _ _ _ r => by rw [r.2.2]; exact id⟩
    · exact fun n => ⟨n, fun _ _ _ _ r => by rw [r.2.2]; exact id⟩
  have hr : link x i x i := ⟨hp, rfl, rfl⟩
  exact ⟨fun _ _ => ⟨h.returned hr, h.symm.returned hr⟩, h.stopped hr, h.symm.stopped hr⟩

include inv in
theorem loop_post {Q : Y → ℕ → Prop} (out : ∀ x i y j, P x i → Path p (c x) i (some (.inl y)) j → Q y j)
    (hp : P x i) {y : Y} (q : Path p (Tree.dagger c x) i (some y) k) : Q y k := by
  obtain ⟨b, l, r, tail⟩ := loop_exits.mp q
  have closed {a i b j} (r : Reach p c a i b j) : P a i → P b j := by
    induction r with
    | refl => exact id
    | step q _ ih => exact fun h => ih (inv _ _ _ _ h q)
  exact out _ _ _ _ (closed r hp) tail

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
