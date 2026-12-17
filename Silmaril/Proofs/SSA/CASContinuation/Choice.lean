module

public import Silmaril.Proofs.SSA.CASContinuation.Cut

/-! Remove the CAS prefix restriction only after simulating its
continuation from the original memory and view. A reused name can
appear in the return, but it will have been bound by the tail. -/

public section
namespace SSA.CASContinuation.Proofs

open Nom RAV CASChoice CASWinners
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {K : Y → Code A X} {D B : Finset A} {out : Val A → Y}
  {y : Y} {m n : Mem A} {V U : RA.View A} {o : Event A X}

private theorem cancel {c : Cfg A X} (h : May c m o) (fr : Disjoint B (supp (𝔸 := A) (c, m))) :
    hide B o = o := by
  cases o <;> try rfl
  exact congrArg Event.ret (Res.nu_eq_of_disjoint (fr.mono_right (returns_supp h)))

private theorem unchanged {C : Finset A} {W : RA.View A} {z : Y}
    (fixed : ∀ π : FinPerm A, π • y = y) (eq : Res.mk B (y, V, m) = Res.mk C (z, W, n)) :
    z = y := by
  obtain ⟨π, image, _⟩ := Res.mk_eq_mk.mp eq
  have hy : π • y = z := congrArg Prod.fst image
  exact hy.symm.trans (fixed π)

private theorem cas_may (he : ∀ (π : FinPerm A) x, π • out x = out (π • x))
    (hk : Captures D K) :
    May (followed (embed (Flip.program out)) K V) m o ↔
      ∃ b, May (St.init (K (out (toNum b))), Views.init V) m o := by
  have hs := Flip.supported he
  have iso := Flip.isolated hs V m
  have rel := Installed.initial hk hs
  let F := fun y => supp (𝔸 := A) ((St.init (K y), Views.init V), m)
  constructor
  · intro h
    obtain ⟨B, y, U, n, u, run, fr, rest, rfl⟩ :=
      split iso rel hk h (F (out (.num 1)) ∪ F (out (.num 2)))
    have r := (may_iff (reset hs run (St.init (K y))) u).mp rest
    rcases (Flip.exits_iff hs).mp ⟨_, _, _, run⟩ with rfl | rfl
    · rw [cancel r (fr.mono_right Finset.subset_union_left)]
      exact ⟨.inl .unit, r⟩
    · rw [cancel r (fr.mono_right Finset.subset_union_right)]
      exact ⟨.inr .unit, r⟩
  · rintro ⟨b, h⟩
    have poss : out (toNum b) = out (.num 1) ∨ out (toNum b) = out (.num 2) := by
      cases b <;> first | exact .inl rfl | exact .inr rfl
    obtain ⟨_, _, _, run⟩ := (Flip.exits_iff (V := V) (m := m) hs).mpr poss
    obtain ⟨_, y, _, _, run', fr, eq, replay⟩ := splice iso rel hk run (F (out (toNum b)))
    have hy := unchanged (fun π => by rw [he]; cases b <;> rfl) eq
    subst y
    have r := replay o ((may_iff (reset hs run' _) o).mpr h)
    rwa [cancel h fr] at r

private theorem toss_may {f : Bit → Y} (fixed : ∀ (π : FinPerm A) b, π • f b = f b)
    (hk : Captures D K) :
    May (followed (embed (toss f)) K V) m o ↔
      ∃ b, May (St.init (K (f b)), Views.init V) m o := by
  have hs := toss_supported fixed
  have iso := toss_isolated hs V m
  have rel := Installed.initial hk hs
  constructor
  · intro h
    obtain ⟨_, _, _, _, u, run, _, rest, rfl⟩ := split iso rel hk h ∅
    obtain ⟨rfl, rfl, rfl, b, rfl⟩ := (toss_exits hs).mp run
    rw [hide_empty]
    exact ⟨b, rest⟩
  · rintro ⟨b, h⟩
    have run := (toss_exits (V := V) (m := m) hs).mpr ⟨rfl, rfl, rfl, b, rfl⟩
    obtain ⟨_, y, _, _, run', _, eq, replay⟩ := splice iso rel hk run ∅
    have hy := unchanged (fun π => fixed π b) eq
    subst y
    obtain ⟨rfl, rfl, rfl, _⟩ := (toss_exits hs).mp run'
    have r := replay o h
    rwa [hide_empty] at r

theorem choice (he : ∀ (π : FinPerm A) x, π • out x = out (π • x)) (hk : Captures D K)
    (V : RA.View A) (m : Mem A) :
    Same (followed (embed (Flip.program out)) K V) m
      (followed (embed (toss (fun b => out (toNum b)))) K V) m := by
  have fixed : ∀ (π : FinPerm A) b, π • out (toNum b) = out (toNum b) := by
    intro π b
    rw [he]
    cases b <;> rfl
  have eq := fun o => (cas_may (V := V) (m := m) (o := o) he hk).trans (toss_may fixed hk).symm
  exact ⟨fun z => eq (.ret z), eq .fault, eq .div, eq .dead⟩

open scoped ProdAlg

theorem flipCas_bind {K : Bit → Code A X} (hk : Captures D K) (V : RA.View A) (m : Mem A) :
    Same (followed (Tree.forget ((flipCas (A := A)).den .unit)) K V) m
      (followed (Tree.forget ((primitive (tested A)).den .unit)) K V) m := by
  erw [flipCas_den (A := A), primitive_den (tested A)]
  have eq : (fun b => isOne (toNum (A := A) b)) = id := by
    funext b
    cases b <;> rfl
  have h := choice (out := isOne) (fun π w => ((tested A).equiv none π w).symm) hk V m
  rwa [eq] at h

end SSA.CASContinuation.Proofs
