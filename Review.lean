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

-- Replay a successful run, recording agreement even at visits described in the new model.
private theorem replay {p q : Model A S} (word : List A) (s t : S)
    (ok : run p word s = some t)
    (step : ∀ a x y, Visits p word s a x → p a x = some y → q a x = some y) :
    run q word s = some t ∧
      ∀ a x, Visits q word s a x → ∃ y, p a x = some y ∧ q a x = some y := by
  induction word generalizing s with
  | nil =>
    refine ⟨ok, ?_⟩
    rintro a x ⟨pre, suf, eq, _⟩
    cases pre <;> simp at eq
  | cons a tail ih =>
    cases hp : p a s with
    | none => simp [run, hp] at ok
    | some z =>
      have hq := step a s z ⟨[], tail, rfl, rfl⟩ hp
      have tailOk : run p tail z = some t := by simpa [run, hp] using ok
      obtain ⟨endEq, agree⟩ := ih z tailOk (by
        rintro b x y ⟨pre, suf, eq, atX⟩
        exact step b x y ⟨a :: pre, suf, by simp [eq], by simpa [run, hp] using atX⟩)
      refine ⟨by simpa [run, hq] using endEq, ?_⟩
      rintro b x ⟨pre, suf, eq, atX⟩
      cases pre with
      | nil =>
        simp [run] at atX
        cases eq
        subst x
        exact ⟨z, hp, hq⟩
      | cons c pre =>
        obtain ⟨rfl, rest⟩ := List.cons.inj eq
        exact agree b x ⟨pre, suf, rest, by simpa [run, hq] using atX⟩

-- The union of the request visits supplies the local replay premise for each word.
private theorem transfer {p q : Model A S} {d : I → Request A S} (hs : Satisfies p d)
    (step : ∀ a x y, footprint p d a x → p a x = some y → q a x = some y) :
    Satisfies q d ∧ ∀ a x, footprint q d a x → ∃ y, p a x = some y ∧ q a x = some y := by
  have each (i : I) := fun t (ok : run p (d i).word (d i).start = some t) =>
    replay (d i).word (d i).start t ok (fun a x y v => step a x y ⟨i, v⟩)
  constructor
  · intro i
    obtain ⟨t, ok, post⟩ := hs i
    exact ⟨t, (each i t ok).1, post⟩
  · rintro a x ⟨i, visit⟩
    obtain ⟨t, ok, _⟩ := hs i
    exact (each i t ok).2 a x visit

theorem coherent_least (f : A → O) (m n : Model O S) (d : I → Request A S)
    (hn : Submodel n m) :
    Satisfies (view f n) d ↔ Satisfies (view f m) d ∧ Submodel (cut f m d) n := by
  constructor
  · intro hs
    obtain ⟨sat, agree⟩ := transfer hs (fun a x y _ => hn (f a) x y)
    refine ⟨sat, ?_⟩
    intro o x y h
    by_cases k : needed f m d o x
    · have my : m o x = some y := by simpa [cut, restrict, k] using h
      obtain ⟨a, rfl, visit⟩ := k
      obtain ⟨z, nz, mz⟩ := agree a x visit
      exact nz.trans (mz.symm.trans my)
    · simp [cut, restrict, k] at h
  · rintro ⟨hs, cover⟩
    apply (transfer hs ?_).1
    intro a x y visit my
    have k : needed f m d (f a) x := ⟨a, rfl, visit⟩
    apply cover (f a) x y
    simpa [cut, restrict, k, view] using my

theorem same_iff_saturated (f : A → O) (m : Model O S) (d : I → Request A S)
    (hs : Satisfies (view f m) d) :
    least (view f m) d = view f (cut f m d) ↔
      (∀ a b x, f a = f b → footprint (view f m) d a x → footprint (view f m) d b x) := by
  constructor
  · intro eq a b x alias visit
    have k : needed f m d (f b) x := ⟨a, alias, visit⟩
    obtain ⟨y, defined, _⟩ := (transfer hs (fun _ _ _ _ h => h)).2 a x visit
    have val : m (f b) x = some y := alias ▸ defined
    apply Classical.byContradiction
    intro missing
    have atB := congrFun (congrFun eq b) x
    simp [least, cut, restrict, view, missing, k, val] at atB
  · intro closed
    funext b x
    have iffKeep : needed f m d (f b) x ↔ footprint (view f m) d b x :=
      ⟨fun ⟨a, alias, visit⟩ => closed a b x alias visit, fun h => ⟨b, rfl, h⟩⟩
    by_cases k : needed f m d (f b) x
    · simp [least, view, cut, restrict, k, iffKeep.mp k]
    · have missing : ¬ footprint (view f m) d b x := fun h => k (iffKeep.mpr h)
      simp [least, view, cut, restrict, k, missing]

end Review
#print axioms Review.coherent_least
#print axioms Review.same_iff_saturated
