module

public import Silmaril.SSA.FiniteConsequence.Defs

/-! # Images and finite prefixes of relational loops -/

@[expose] public section

namespace Silmaril.Proofs.SSA.FiniteConsequence

open _root_.SSA.TypeModel Silmaril.SSA.FiniteConsequence.Arrow

universe u
variable {D E A A' B C : Type u}

def outputs (r : D × A → Set B) (X : Set (D × A)) : Set (D × B) :=
  {p | ∃ a, (p.1, a) ∈ X ∧ p.2 ∈ r (p.1, a)}

def exits (r : D × A → Set (B ⊕ A)) (X : Set (D × A)) : Set (D × B) :=
  outputs (fun p => Sum.inl ⁻¹' r p) X

def continues (r : D × A → Set (B ⊕ A)) (X : Set (D × A)) : Set (D × A) :=
  outputs (fun p => Sum.inr ⁻¹' r p) X

variable {r : D × A → Set (B ⊕ A)} {X Y : Set (D × A)} {d : D} {a : A}

theorem visits_closed (h : Visits r X d a) (P : A → Prop)
    (start : ∀ b, (d, b) ∈ X → P b) (more : ∀ b c, P b → Sum.inr c ∈ r (d, b) → P c) : P a := by
  induction h with
  | start x => exact start _ x
  | more _ e ih => exact more _ _ ih e

theorem reachable_empty (r : D × A → Set (B ⊕ A)) : reachable r ∅ = ∅ :=
  Set.ext fun _ => ⟨fun h => visits_closed h (fun _ => False) (fun _ e => e) (fun _ _ e _ => e),
    fun e => e.elim⟩

theorem reachable_union (r : D × A → Set (B ⊕ A)) (X Y : Set (D × A)) :
    reachable r (X ∪ Y) = reachable r X ∪ reachable r Y := by
  ext ⟨d, a⟩
  constructor
  · intro h
    exact visits_closed h (fun b => Visits r X d b ∨ Visits r Y d b)
      (fun _ s => s.imp Visits.start Visits.start)
      (fun _ _ s t => s.imp (fun h => h.more t) (fun h => h.more t))
  · rintro (h | h)
    · exact visits_closed h _ (fun _ e => .start (.inl e)) (fun _ _ h t => h.more t)
    · exact visits_closed h _ (fun _ e => .start (.inr e)) (fun _ _ h t => h.more t)

theorem first_step (r : D × A → Set (B ⊕ A)) (X : Set (D × A)) :
    reachable r X = X ∪ reachable r (continues r X) := by
  ext ⟨d, a⟩
  constructor
  · intro h
    refine visits_closed h (fun b => (d,b) ∈ X ∨ Visits r (continues r X) d b)
      (fun _ s => .inl s) ?_
    rintro b c (s | v) t
    · exact .inr (.start ⟨b, s, t⟩)
    · exact .inr (v.more t)
  · rintro (s | v)
    · exact .start s
    · exact visits_closed v (Visits r X d) (fun _ ⟨_, s, t⟩ => .more (.start s) t)
        (fun _ _ h t => h.more t)

theorem run_from (h : Visits r X d a) {b : B} (run : Rel.Run r d a b) :
    (d, b) ∈ outputs (Rel.iter r) X := by
  induction h with
  | start s => exact ⟨_, s, run⟩
  | more _ t ih => exact ih (.step t run)

theorem run_to {b : B} (h : Rel.Run r d a b) (v : Visits r X d a) :
    (d, b) ∈ exits r (reachable r X) := by
  induction h with
  | done t => exact ⟨_, v, t⟩
  | step t _ ih => exact ih (v.more t)

theorem outputs_iter (r : D × A → Set (B ⊕ A)) (X : Set (D × A)) :
    outputs (Rel.iter r) X = exits r (reachable r X) :=
  Set.ext fun _ => ⟨fun ⟨_, s, t⟩ => run_to t (.start s), fun ⟨_, s, t⟩ => run_from s (.done t)⟩

/-- Image commutes with reachability when every continuing edge
projects and every projected edge lifts. -/
theorem reachable_image {s : E × A' → Set (C ⊕ A')} (u : D → E) (v : D × A → A')
    (law : ∀ d a b, Sum.inr b ∈ s (u d, v (d,a)) ↔
      ∃ c, Sum.inr c ∈ r (d,a) ∧ v (d,c) = b) (X : Set (D × A)) :
    (fun p => (u p.1, v p)) '' reachable r X =
      reachable s ((fun p => (u p.1, v p)) '' X) := by
  ext ⟨e, b⟩
  constructor
  · rintro ⟨⟨d, a⟩, h, eq⟩
    cases eq
    exact visits_closed h (fun c => Visits s _ (u d) (v (d,c)))
      (fun c hc => .start ⟨(d,c), hc, rfl⟩)
      (fun c t hc ht => hc.more ((law d c _).mpr ⟨t, ht, rfl⟩))
  · intro h
    refine visits_closed h (fun b => (e,b) ∈ (fun p => (u p.1, v p)) '' reachable r X) ?_ ?_
    · rintro _ ⟨p, hp, eq⟩
      exact ⟨p, .start hp, eq⟩
    · rintro _ b ⟨⟨d,a⟩, ha, eq⟩ hb
      cases eq
      obtain ⟨c, hc, rfl⟩ := (law d a b).mp hb
      exact ⟨(d,c), .more ha hc, rfl⟩

theorem reachable_congr {s : D × A → Set (C ⊕ A)}
    (h : ∀ p b, Sum.inr b ∈ s p ↔ Sum.inr b ∈ r p) (X : Set (D × A)) :
    reachable r X = reachable s X := by
  have eq := reachable_image (r := r) (s := s) id Prod.snd (fun d a b => by simpa using h (d,a) b) X
  simpa using eq

end Silmaril.Proofs.SSA.FiniteConsequence
