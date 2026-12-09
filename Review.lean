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

-- Private helper lemmas for runs, submodels, and visited pairs.

/-- Running a concatenated word threads the intermediate state through `Option.bind`. -/
private theorem run_append {α : Type _} {σ : Type _} (m : Model α σ) (p q : List α) (s : σ) :
    run m (p ++ q) s = (run m p s).bind (run m q) := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih =>
    simp only [List.cons_append, run]
    cases m a s with
    | none => rfl
    | some x => exact ih x

/-- Extending a model preserves every defined run. -/
private theorem run_mono {α : Type _} {σ : Type _} {m₁ m₂ : Model α σ}
    (hsub : Submodel m₁ m₂) {w : List α} {s t : σ} (hrun : run m₁ w s = some t) :
    run m₂ w s = some t := by
  induction w generalizing s with
  | nil => exact hrun
  | cons a w ih =>
    simp only [run] at hrun ⊢
    cases hstep : m₁ a s with
    | none => simp [hstep] at hrun
    | some x =>
      simp only [hstep, Option.bind_some] at hrun
      rw [hsub a s x hstep, Option.bind_some]
      exact ih hrun

/-- A defined run is preserved by any model agreeing with the reference on its visited pairs. -/
private theorem run_of_visits {α : Type _} {σ : Type _} {m₁ m₂ : Model α σ}
    {w : List α} {s t : σ} (hrun : run m₁ w s = some t)
    (hagree : ∀ a x y, Visits m₁ w s a x → m₁ a x = some y → m₂ a x = some y) :
    run m₂ w s = some t := by
  induction w generalizing s with
  | nil => exact hrun
  | cons a w ih =>
    simp only [run] at hrun ⊢
    cases hstep : m₁ a s with
    | none => simp [hstep] at hrun
    | some x =>
      simp only [hstep, Option.bind_some] at hrun
      have hva : Visits m₁ (a :: w) s a s := ⟨[], w, rfl, rfl⟩
      rw [hagree a s x hva hstep, Option.bind_some]
      apply ih hrun
      intro b y z hv hby
      rcases hv with ⟨p, q, rfl, hp⟩
      exact hagree b y z ⟨a :: p, q, rfl, by simp [run, hstep, hp]⟩ hby

/-- If a submodel completes a word, it defines every instruction–state pair visited by the supermodel. -/
private theorem step_defined_of_submodel_visit {α : Type _} {σ : Type _} {m₁ m₂ : Model α σ}
    (hsub : Submodel m₁ m₂) {w : List α} {s t : σ} {a : α} {x : σ}
    (hrun : run m₁ w s = some t) (hvis : Visits m₂ w s a x) :
    ∃ y, m₁ a x = some y := by
  rcases hvis with ⟨p, q, rfl, hp₂⟩
  rw [run_append] at hrun
  cases hp₁ : run m₁ p s with
  | none => simp [hp₁] at hrun
  | some x' =>
    have hx : x' = x := Option.some.inj ((run_mono hsub hp₁).symm.trans hp₂)
    subst hx
    simp only [hp₁, Option.bind_some, run] at hrun
    cases hstep : m₁ a x' with
    | none => simp [hstep] at hrun
    | some y => exact ⟨y, rfl⟩

theorem coherent_least (f : A → O) (m n : Model O S) (d : I → Request A S)
    (hn : Submodel n m) :
    Satisfies (view f n) d ↔ Satisfies (view f m) d ∧ Submodel (cut f m d) n := by
  constructor
  · intro hsn
    have hvn : Submodel (view f n) (view f m) := fun a s t h => hn (f a) s t h
    constructor
    · -- Lift each satisfying run from `view f n` to `view f m`.
      intro i
      rcases hsn i with ⟨t, hrun, hpost⟩
      exact ⟨t, run_mono hvn hrun, hpost⟩
    · -- Every operation–state pair retained in `cut` is visited by some request, hence defined in `n`.
      intro o x t hcut
      simp only [cut, restrict] at hcut
      by_cases hneed : needed f m d o x
      · simp only [hneed, ↓reduceIte] at hcut
        rcases hneed with ⟨a, rfl, i, hvis⟩
        rcases hsn i with ⟨t', hrun, _⟩
        rcases step_defined_of_submodel_visit hvn hrun hvis with ⟨y, hna⟩
        have hy : y = t := Option.some.inj ((hn (f a) x y hna).symm.trans hcut)
        exact hy ▸ hna
      · simp [hneed] at hcut
  · rintro ⟨hsm, hcut⟩ i
    -- Each satisfying run of `view f m` only uses pairs retained in `cut`, hence present in `n`.
    rcases hsm i with ⟨t, hrun, hpost⟩
    refine ⟨t, run_of_visits hrun ?_, hpost⟩
    intro a x y hvis hma
    have hneed : needed f m d (f a) x := ⟨a, rfl, i, hvis⟩
    have hc : cut f m d (f a) x = some y := by
      simp [cut, restrict, hneed, view] at hma ⊢
      exact hma
    exact hcut (f a) x y hc

theorem same_iff_saturated (f : A → O) (m : Model O S) (d : I → Request A S)
    (hs : Satisfies (view f m) d) :
    least (view f m) d = view f (cut f m d) ↔
      (∀ a b x, f a = f b → footprint (view f m) d a x → footprint (view f m) d b x) := by
  constructor
  · -- If `(a, x)` is in the footprint, `hs` ensures `m (f a) x` is defined; equality forces `(b, x)` in.
    intro heq a b x hfab hfp
    rcases hfp with ⟨i, hvis⟩
    rcases hs i with ⟨t, hrun, _⟩
    rcases step_defined_of_submodel_visit (fun _ _ _ h => h) hrun hvis with ⟨y, hma⟩
    have hmb : m (f b) x = some y := hfab ▸ hma
    have hpt : least (view f m) d b x = view f (cut f m d) b x := congrFun (congrFun heq b) x
    have hneed : needed f m d (f b) x := ⟨a, hfab, i, hvis⟩
    simp only [least, view, cut, restrict, hneed, ↓reduceIte] at hpt
    by_cases hfb : footprint (view f m) d b x
    · exact hfb
    · simp [hfb, hmb] at hpt
  · -- When the footprint is closed under `f`-aliasing, `footprint` and `needed ∘ f` coincide.
    intro hsat
    funext b x
    simp only [least, view, cut, restrict]
    by_cases hfb : footprint (view f m) d b x
    · have hneed : needed f m d (f b) x := ⟨b, rfl, hfb⟩
      simp [hfb, hneed]
    · have hneed : ¬ needed f m d (f b) x := by
        rintro ⟨a, hfab, hfp⟩
        exact hfb (hsat a b x hfab hfp)
      simp [hfb, hneed]

end Review
#print axioms Review.coherent_least
#print axioms Review.same_iff_saturated
