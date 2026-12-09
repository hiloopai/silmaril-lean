import Silmaril.Semantics.MaurerWP.Footprint.Defs

namespace Review
open Silmaril.Semantics.MaurerWP
universe u v w j
variable {A : Type u} {O : Type v} {S : Type w} {I : Type j}

def view (f : A → O) (m : Model O S) : Model A S := fun a s => m (f a) s

def needed (f : A → O) (m : Model O S) (d : I → Request A S) (o : O) (x : S) : Prop :=
  ∃ a, f a = o ∧ footprint (view f m) d a x

noncomputable def cut (f : A → O) (m : Model O S) (d : I → Request A S) : Model O S :=
  restrict m (needed f m d)

-- private helpers allowed after here

-- A defined first step shifts every nonempty witnessing prefix to the tail.
private theorem visits_cons {m : Model A S} {a : A} {s y : S} (h : m a s = some y)
    (w : List A) (b : A) (x : S) :
    Visits m (a :: w) s b x ↔ (a = b ∧ s = x) ∨ Visits m w y b x := by
  constructor
  · rintro ⟨p, q, hw, hr⟩
    cases p with
    | nil =>
      cases hw
      exact .inl ⟨rfl, Option.some.inj hr⟩
    | cons c p =>
      cases hw
      exact .inr ⟨p, q, rfl, by simpa [run, h] using hr⟩
  · rintro (⟨rfl, rfl⟩ | ⟨p, q, rfl, hr⟩)
    · exact ⟨[], w, rfl, rfl⟩
    · exact ⟨a :: p, q, rfl, by simpa [run, h] using hr⟩

-- Below a fixed reference, definedness on its visits suffices for exact replay.
private theorem replay {n m : Model A S} (hn : Submodel n m) (w : List A) (s t : S) :
    run n w s = some t ↔ run m w s = some t ∧
      ∀ a x, Visits m w s a x → ∃ y, n a x = some y := by
  induction w generalizing s with
  | nil => simp [run, Visits]
  | cons a w ih =>
    cases h : n a s with
    | none =>
      constructor
      · simp [run, h]
      · intro hs
        obtain ⟨y, hy⟩ := hs.2 a s ⟨[], w, rfl, rfl⟩
        simp [h] at hy
    | some y =>
      have hm := hn a s y h
      rw [run, run, h, hm]
      change run n w y = some t ↔ run m w y = some t ∧ _
      rw [ih]
      constructor
      · rintro ⟨hr, hv⟩
        refine ⟨hr, fun b x hx => ?_⟩
        rcases (visits_cons hm w b x).mp hx with ⟨rfl, rfl⟩ | ht
        · exact ⟨y, h⟩
        · exact hv b x ht
      · rintro ⟨hr, hv⟩
        exact ⟨hr, fun b x ht => hv b x ((visits_cons hm w b x).mpr (.inr ht))⟩

private theorem defined_on {n m : Model A S} {d : I → Request A S}
    (hn : Submodel n m) (hs : Satisfies n d) {a : A} {x : S} (ha : footprint m d a x) :
    ∃ y, n a x = some y := by
  obtain ⟨i, hv⟩ := ha
  obtain ⟨t, hr, _⟩ := hs i
  exact ((replay hn _ _ _).mp hr).2 a x hv

private theorem kept {m : Model O S} {k : O → S → Prop} {o : O} {x y : S}
    (h : restrict m k o x = some y) : k o x ∧ m o x = some y := by
  unfold restrict at h
  split at h
  next hk => exact ⟨hk, h⟩
  next => contradiction

theorem coherent_least (f : A → O) (m n : Model O S) (d : I → Request A S)
    (hn : Submodel n m) :
    Satisfies (view f n) d ↔ Satisfies (view f m) d ∧ Submodel (cut f m d) n := by
  have hv : Submodel (view f n) (view f m) := fun a => hn (f a)
  constructor
  · intro hs
    constructor
    · intro i
      obtain ⟨t, hr, hp⟩ := hs i
      exact ⟨t, ((replay hv _ _ _).mp hr).1, hp⟩
    · intro o x y h
      obtain ⟨⟨a, rfl, ha⟩, hm⟩ := kept h
      obtain ⟨z, hz⟩ := defined_on hv hs ha
      -- The reference fixes the result even if several aliases demand this step.
      have : z = y := Option.some.inj ((hv a x z hz).symm.trans hm)
      exact this ▸ hz
  · rintro ⟨hs, hc⟩ i
    obtain ⟨t, hr, hp⟩ := hs i
    refine ⟨t, (replay hv _ _ _).mpr ⟨hr, ?_⟩, hp⟩
    intro a x hx
    have ha : footprint (view f m) d a x := ⟨i, hx⟩
    obtain ⟨y, hy⟩ := defined_on (fun _ _ _ h => h) hs ha
    have hk : needed f m d (f a) x := ⟨a, rfl, ha⟩
    exact ⟨y, hc (f a) x y (by rw [cut, restrict, ite_eq_left hk]; exact hy)⟩

theorem same_iff_saturated (f : A → O) (m : Model O S) (d : I → Request A S)
    (hs : Satisfies (view f m) d) :
    least (view f m) d = view f (cut f m d) ↔
      (∀ a b x, f a = f b → footprint (view f m) d a x → footprint (view f m) d b x) := by
  constructor
  · intro he a b x hab ha
    -- Success makes a kept step observable at every alias.
    obtain ⟨y, hy⟩ := defined_on (fun _ _ _ h => h) hs ha
    have hk : needed f m d (f b) x := ⟨a, hab, ha⟩
    have hb : least (view f m) d b x = some y := by
      rw [he]
      change restrict m (needed f m d) (f b) x = some y
      rw [restrict, ite_eq_left hk, ← hab]
      exact hy
    exact (kept hb).1
  · intro sat
    funext b x
    have hk : needed f m d (f b) x ↔ footprint (view f m) d b x := by
      constructor
      · rintro ⟨a, hab, ha⟩
        exact sat a b x hab ha
      · exact fun hb => ⟨b, rfl, hb⟩
    change restrict (view f m) (footprint (view f m) d) b x =
      restrict m (needed f m d) (f b) x
    unfold restrict
    split
    next hb => rw [ite_eq_left (hk.mpr hb)]; rfl
    next hb => rw [ite_eq_right (mt hk.mp hb)]

end Review
#print axioms Review.coherent_least
#print axioms Review.same_iff_saturated
