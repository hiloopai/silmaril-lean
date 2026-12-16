module

public import Silmaril.SSA.HeapLocal.Order.Defs

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y Z : Obj A}

theorem below_antisymm {f g : K X Y} (hf : Below f g) (hg : Below g f) : f = g := by
  refine Hom.ext fun x => Local.ext ((f.map_fp x).trans (g.map_fp x).symm) ?_
  rcases e : (f x).run with r | ⟨⟩
  · exact (hf x r e).symm
  · rcases d : (g x).run with r | ⟨⟩
    · exact e.symm.trans (hg x r d)
    · rfl

theorem kc_hits (f : K X Y) (g : K Y Z) (x : X) (r : Res A Z) :
    Hits (kc f g) x r ↔ ∃ B y v, Hits f x (Res.mk B y) ∧ Hits g y v ∧ r = Res.nu B v := by
  change (extend g (f x)).run = .inl r ↔ _
  constructor
  · intro e
    rcases Out.fresh (f x).run ∅ with hf | ⟨B, y, hf, _⟩
    · rw [extend_fail g hf] at e; cases e
    · rw [extend_ok g hf] at e
      rcases hg : (g y).run with v | ⟨⟩
      · rw [hg] at e; exact ⟨B, y, v, hf, hg, Sum.inl.inj e.symm⟩
      · rw [hg] at e; cases e
  · rintro ⟨B, y, v, hf, hg, rfl⟩
    exact (extend_ok g hf).trans (congrArg (Out.hide B) hg)

theorem below_kc {f f' : K X Y} {g g' : K Y Z} (hf : Below f f') (hg : Below g g') :
    Below (kc f g) (kc f' g') := by
  intro x r hx
  obtain ⟨B, y, v, e, d, he⟩ := (kc_hits f g x r).mp hx
  exact (kc_hits f' g' x r).mpr ⟨B, y, v, hf _ _ e, hg _ _ d, he⟩

theorem union_kc_left {f : ℕ → K X Y} {p : K X Y} (hf : UnionGraph f p) (g : K Y Z) :
    UnionGraph (fun n => kc (f n) g) (kc p g) := by
  intro x r
  constructor
  · intro h
    obtain ⟨B, y, v, e, d, he⟩ := (kc_hits p g x r).mp h
    obtain ⟨n, hn⟩ := (hf _ _).mp e
    exact ⟨n, (kc_hits _ _ _ _).mpr ⟨B, y, v, hn, d, he⟩⟩
  · rintro ⟨n, hn⟩; exact below_kc (hf.upper n) (below_refl _) _ _ hn

theorem union_kc_right (f : K X Y) {g : ℕ → K Y Z} {q : K Y Z} (hg : UnionGraph g q) :
    UnionGraph (fun n => kc f (g n)) (kc f q) := by
  intro x r
  constructor
  · intro h
    obtain ⟨B, y, v, e, d, he⟩ := (kc_hits f q x r).mp h
    obtain ⟨n, hn⟩ := (hg _ _).mp d
    exact ⟨n, (kc_hits _ _ _ _).mpr ⟨B, y, v, e, hn, he⟩⟩
  · rintro ⟨n, hn⟩; exact below_kc (below_refl _) (hg.upper n) _ _ hn

variable (f : ℕ → K X Y)

theorem limitAt_fp (x : X) : (limitAt f x).heap = X.fp x := by
  unfold limitAt
  split
  · exact (f _).map_fp x
  · rfl

theorem limitAt_smul (π : FinPerm A) (x : X) : limitAt f (π • x) = π • limitAt f x := by
  classical
  have h : ∀ n, (∃ r, Hits (f n) (π • x) r) ↔ ∃ r, Hits (f n) x r := by
    intro n
    unfold Hits
    rw [← run_smul (f n)]
    rcases (f n x).run with r | ⟨⟩
    · exact iff_of_true ⟨π • r, rfl⟩ ⟨r, rfl⟩
    · exact iff_of_false (fun ⟨_, e⟩ => by cases e) (fun ⟨_, e⟩ => by cases e)
  unfold limitAt
  simp_rw [h]
  split
  · exact (f _).map_smul π x
  · exact Local.ext (X.fp_smul π x) rfl

theorem limitAt_hits (hf : Increasing f) (x : X) (r : Res A Y) :
    (limitAt f x).run = .inl r ↔ ∃ n, Hits (f n) x r := by
  classical
  unfold limitAt
  split
  next h =>
    refine ⟨fun e => ⟨_, e⟩, ?_⟩
    rintro ⟨n, hn⟩
    obtain ⟨s, hs⟩ := Nat.find_spec h
    have e := hf.le (Nat.find_min' h ⟨r, hn⟩) _ _ hs
    exact hs.trans (e.symm.trans hn)
  next h =>
    exact iff_of_false (by intro e; cases e) (fun ⟨n, hn⟩ => h ⟨n, r, hn⟩)

end Silmaril.SSA.HeapLocal.Proofs
