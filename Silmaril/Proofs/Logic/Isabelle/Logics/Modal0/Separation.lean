module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Laws
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Derivations
import Mathlib.Order.Zorn

@[expose] public section

/-! # Saturating the two sides of an underivable sequent -/

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Canonical

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.Modal0
open Silmaril.Logic.Institution

abbrev Theory (k : Frame) := Syntactic.Theory (Ground.nativeER (system (.regular k)))
variable {k : Frame} (T : Theory k) {L R : Context} {p : Formula}

abbrev Sequent (L R : Context) : Prop := Judgment.seq L R ∈ T.sentences

theorem lift₀ (h : Derives (.regular k) [] L R) : Sequent T L R :=
  T.closed _ ⟨[], by simp, h⟩

theorem lift₁ {X Y : Context} (h : Sequent T X Y)
    (d : Derives (.regular k) [.seq X Y] L R) : Sequent T L R :=
  T.closed _ ⟨[.seq X Y], List.forall_mem_singleton.mpr h, d⟩

theorem assumption (k : Frame) (L R : Context) : Derives (.regular k) [.seq L R] L R :=
  ⟨.assume _, .assume (List.mem_cons_self ..), rfl⟩

private theorem lk {r ps z} (step : LK0.Step ops r ps z)
    (h : ∀ a ∈ ps, Sequent T a.1 a.2) : Sequent T z.1 z.2 := by
  refine T.closed _ ⟨ps.map judgment, ?_, infer (.lk step) ?_⟩
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    exact h a ha
  · exact fun j hj => ⟨.assume j, .assume hj, rfl⟩

private theorem applyOne {r x z} (step : LK0.Step ops r [x] z)
    (h : Sequent T x.1 x.2) : Sequent T z.1 z.2 :=
  lk T step (List.forall_mem_singleton.mpr h)

private theorem enlarge {P : Context → Prop} {A B : Context}
    (thin : ∀ x y, P y → P (x ++ y))
    (swap : ∀ x y z t, P (x ++ y ++ z ++ t) → P (x ++ z ++ y ++ t))
    (contract : ∀ x y t, P (x ++ y ++ y ++ t) → P (x ++ y ++ t))
    (h : P A) (sub : A ⊆ B) : P B := by
  have del : ∀ C : Context, C ⊆ B → P (B ++ C) → P B := by
    intro C hc d
    induction C with
    | nil => simpa using d
    | cons p C ih =>
      apply ih (fun _ e => hc (List.mem_cons_of_mem _ e))
      obtain ⟨x, y, rfl⟩ := List.mem_iff_append.mp (hc (List.mem_cons_self ..))
      have hd := swap (x ++ [p]) y [p] C (by simpa [List.append_assoc] using d)
      simpa [List.append_assoc] using contract x [p] (y ++ C)
        (by simpa [List.append_assoc] using hd)
  exact del A sub (thin B A h)

theorem weaken {L' R' : Context} (h : Sequent T L R) (a : L ⊆ L') (b : R ⊆ R') :
    Sequent T L' R' := by
  have d : Sequent T L' R := enlarge (P := fun X => Sequent T X R)
    (fun x y => applyOne T (.thinLS [] x y R))
    (fun x y z t => applyOne T (.exchLS x y z t R))
    (fun x y t => applyOne T (.contLS x y t R)) h a
  exact enlarge (P := Sequent T L')
    (fun x y => applyOne T (.thinRS L' [] x y))
    (fun x y z t => applyOne T (.exchRS L' x y z t))
    (fun x y t => applyOne T (.contRS L' x y t)) d b

abbrev Fits (A : Set Formula) (xs : Context) : Prop := ∀ p ∈ xs, p ∈ A

def Apart (A B : Set Formula) : Prop :=
  ∀ L R, Fits A L → Fits B R → ¬ Sequent T L R

variable {A B : Set Formula}

private theorem without (h : Fits (insert p A) L) :
    ∃ X : Context, Fits A X ∧ L ⊆ X ++ [p] := by
  refine ⟨L.filter (· ≠ p), ?_, ?_⟩
  · intro q hq
    simp only [List.mem_filter, decide_eq_true_eq] at hq
    exact (h q hq.1).resolve_left hq.2
  · intro q hq
    by_cases e : q = p <;> simp [e, hq]

theorem obstructL (h : ¬ Apart T (insert p A) B) :
    ∃ L R, Fits A L ∧ Fits B R ∧ Sequent T (L ++ [p]) R := by
  unfold Apart at h
  push Not at h
  obtain ⟨L, R, hl, hr, d⟩ := h
  obtain ⟨X, hx, hs⟩ := without hl
  exact ⟨X, R, hx, hr, weaken T d hs (fun _ h => h)⟩

private theorem split (h : Apart T A B) (p : Formula) :
    Apart T (insert p A) B ∨ Apart T A (insert p B) := by
  by_contra! hn
  obtain ⟨L, R, hl, hr, d⟩ := obstructL T hn.1
  have he := hn.2
  unfold Apart at he
  push Not at he
  obtain ⟨X, Y, hx, hy, e⟩ := he
  obtain ⟨Z, hz, hs⟩ := without hy
  apply h (L ++ X) (R ++ Z) (by simpa [Fits, or_imp, forall_and] using And.intro hl hx)
    (by simpa [Fits, or_imp, forall_and] using And.intro hr hz)
  apply lk T (.cut (L ++ X) (R ++ Z) p)
  simp only [List.forall_mem_cons]
  exact ⟨weaken T e (by grind) (by grind), weaken T d (by grind) (by grind), by simp⟩

private abbrev Pair := Set Formula × Set Formula

private theorem finite_stage {c : Set Pair} (hc : IsChain (· ≤ ·) c)
    (f : Pair → Set Formula) (hf : Monotone f) (hne : c.Nonempty)
    (hh : Fits {p | ∃ x ∈ c, p ∈ f x} L) : ∃ x ∈ c, Fits (f x) L := by
  induction L with
  | nil => obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, by simp [Fits]⟩
  | cons p l ih =>
    obtain ⟨x, hx, hp⟩ := hh p (List.mem_cons_self ..)
    obtain ⟨y, hy, ht⟩ := ih (fun q hq => hh q (List.mem_cons_of_mem _ hq))
    rcases hc.total hx hy with h | h
    · exact ⟨y, hy, List.forall_mem_cons.mpr ⟨hf h hp, ht⟩⟩
    · exact ⟨x, hx, List.forall_mem_cons.mpr ⟨hp, fun q hq => hf h (ht q hq)⟩⟩

private theorem maximal (h : Apart T A B) :
    ∃ x : Pair, (A, B) ≤ x ∧ Maximal (fun y : Pair => Apart T y.1 y.2) x := by
  apply zorn_le_nonempty₀ {x : Pair | Apart T x.1 x.2} _ (A, B) h
  intro c sub hc y hy
  refine ⟨({p | ∃ x ∈ c, p ∈ x.1}, {p | ∃ x ∈ c, p ∈ x.2}), ?_,
    fun x hx => ⟨fun _ hp => ⟨x, hx, hp⟩, fun _ hp => ⟨x, hx, hp⟩⟩⟩
  intro L R hl hr
  obtain ⟨a, ha, al⟩ := finite_stage hc Prod.fst (fun _ _ le => le.1) ⟨y, hy⟩ hl
  obtain ⟨b, hb, br⟩ := finite_stage hc Prod.snd (fun _ _ le => le.2) ⟨y, hy⟩ hr
  rcases hc.total ha hb with e | e
  · exact sub hb L R (fun p hp => e.1 (al p hp)) br
  · exact sub ha L R al (fun p hp => e.2 (br p hp))

/-- A complete truth assignment respecting every sequent in the theory. -/
structure World where
  yes : Set Formula
  closed : ∀ {L R}, Sequent T L R → LK0.Holds (· ∈ yes) (L, R)

theorem extend (h : Apart T A B) :
    ∃ w : World T, A ⊆ w.yes ∧ ∀ p ∈ B, p ∉ w.yes := by
  obtain ⟨⟨X, Y⟩, ⟨ha, hb⟩, hxy, hm⟩ := maximal T h
  have total (p : Formula) : p ∈ X ∨ p ∈ Y := by
    rcases split T hxy p with hl | hr
    · exact .inl ((hm (y := (insert p X, Y)) hl ⟨Set.subset_insert .., le_rfl⟩).1
        (Set.mem_insert ..))
    · exact .inr ((hm (y := (X, insert p Y)) hr ⟨le_rfl, Set.subset_insert ..⟩).2
        (Set.mem_insert ..))
  have closed {L R} (d : Sequent T L R) : LK0.Holds (· ∈ X) (L, R) := by
    intro hl
    by_contra! hn
    exact hxy L R hl (fun p hp => (total p).resolve_left (hn p hp)) d
  refine ⟨⟨X, @closed⟩, ha, fun p hp hx => ?_⟩
  exact hxy [p] [p] (List.forall_mem_singleton.mpr hx) (List.forall_mem_singleton.mpr (hb hp))
    (lift₀ T (lk₀ (.basic [] p [] [] [])))

theorem counterworld (h : ¬ Sequent T L R) :
    ∃ w : World T, Fits w.yes L ∧ Fits w.yesᶜ R := by
  obtain ⟨w, hl, hr⟩ := extend T (A := {p | p ∈ L}) (B := {p | p ∈ R})
    (fun _ _ a b d => h (weaken T d a b))
  exact ⟨w, hl, hr⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Canonical
