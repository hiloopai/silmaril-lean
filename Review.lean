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

-- Preserve steps at source visits to replay a successful word. Every visit in
-- the replay then has a common, defined successor in the two models.
private theorem replay (src dst : Model A S) {word : List A} {Q : S → Prop} {s : S}
    (ok : wp src word Q s)
    (keep : ∀ a x y, Visits src word s a x → src a x = some y → dst a x = some y) :
    wp dst word Q s ∧
      ∀ a x, Visits dst word s a x → ∃ y, src a x = some y ∧ dst a x = some y := by
  induction word generalizing s with
  | nil =>
    refine ⟨ok, ?_⟩
    rintro a x ⟨p, q, heq, _⟩
    cases p <;> cases heq
  | cons b rest ih =>
    cases h : src b s with
    | none => simp [wp, run, h] at ok
    | some r =>
      have hd := keep b s r ⟨[], rest, rfl, rfl⟩ h
      have tailOk : wp src rest Q r := by simpa [wp, run, h] using ok
      obtain ⟨tailDst, shared⟩ := ih tailOk (by
        rintro a x y ⟨p, q, heq, hp⟩
        apply keep a x y
        exact ⟨b :: p, q, congrArg (List.cons b) heq, by simp [run, h, hp]⟩)
      refine ⟨by simpa [wp, run, hd] using tailDst, ?_⟩
      rintro a x ⟨p, q, heq, hp⟩
      cases p with
      | nil =>
        cases heq
        cases hp
        exact ⟨r, h, hd⟩
      | cons c p =>
        obtain ⟨rfl, hrest⟩ := List.cons.inj heq
        exact shared a x ⟨p, q, hrest, by simpa [run, hd] using hp⟩

theorem coherent_least (f : A → O) (m n : Model O S) (d : I → Request A S)
    (hn : Submodel n m) :
    Satisfies (view f n) d ↔ Satisfies (view f m) d ∧ Submodel (cut f m d) n := by
  constructor
  · intro hs
    have lifted (i : I) :=
      replay (view f n) (view f m) (hs i) (fun a x y _ => hn (f a) x y)
    refine ⟨fun i => (lifted i).1, ?_⟩
    intro o x t step
    by_cases need : needed f m d o x
    · simp [cut, restrict, need] at step
      obtain ⟨a, rfl, i, hv⟩ := need
      obtain ⟨y, inN, inM⟩ := (lifted i).2 a x hv
      exact (inN.trans inM.symm).trans step
    · simp [cut, restrict, need] at step
  · rintro ⟨hs, included⟩ i
    -- Each visited alias witnesses that its underlying operation survives the cut.
    refine (replay (view f m) (view f n) (hs i) ?_).1
    intro a x y hv step
    have need : needed f m d (f a) x := ⟨a, rfl, i, hv⟩
    apply included (f a) x y
    simpa [cut, restrict, need, view] using step

theorem same_iff_saturated (f : A → O) (m : Model O S) (d : I → Request A S)
    (hs : Satisfies (view f m) d) :
    least (view f m) d = view f (cut f m d) ↔
      (∀ a b x, f a = f b → footprint (view f m) d a x → footprint (view f m) d b x) := by
  constructor
  · intro eq a b x hab ha
    have need : needed f m d (f b) x := ⟨a, hab, ha⟩
    -- Success makes a missing alias observable: the cut returns some, not none.
    obtain ⟨i, hv⟩ := ha
    obtain ⟨y, step, _⟩ :=
      (replay (view f m) (view f m) (hs i) (fun _ _ _ _ h => h)).2 a x hv
    change m (f a) x = some y at step
    rw [hab] at step
    by_cases hb : footprint (view f m) d b x
    · exact hb
    · have atB := congrFun (congrFun eq b) x
      simp [least, view, cut, restrict, hb, need, step] at atB
  · intro sat
    funext b x
    have guards : footprint (view f m) d b x ↔ needed f m d (f b) x :=
      ⟨fun h => ⟨b, rfl, h⟩, fun ⟨a, e, h⟩ => sat a b x e h⟩
    simp only [least, view, cut, restrict]
    rw [propext guards]

end Review
#print axioms Review.coherent_least
#print axioms Review.same_iff_saturated
