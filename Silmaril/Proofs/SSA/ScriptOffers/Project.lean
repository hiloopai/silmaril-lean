module

public import Silmaril.SSA.ScriptOffers.Trace.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Choice.Thms

/-! Project the results of an open source batch without discarding its children. -/

public section

namespace SSA.ScriptOffers.Proofs

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X Y : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [Nominal A Y]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]

variable {Z : Type u} {τ : X → Z}
  {M : Machine A S W} {sem : F → Set (Part A W F)}

omit [Nominal A X] [Nominal A Y] in
private theorem stretch {g : Part A W F} {a b : Core A S W F (Y ⊕ X)}
    {σ : Cfg A S W F (Y ⊕ Z)} (walk : Steps M sem g a b)
    (rel : PRel (Img τ) (ImgX τ) a.2 σ) :
    ∃ t, Steps M sem g (a.1, σ) (b.1, t) ∧ PRel (Img τ) (ImgX τ) b.2 t := by
  induction walk with
  | refl => exact ⟨σ, .refl, rel⟩
  | @tail x y _ step ih =>
    obtain ⟨u, path, h⟩ := ih
    obtain ⟨_, _⟩ := x
    obtain ⟨_, _⟩ := y
    cases step with
    | mk fit event fresh =>
      obtain ⟨v, step', keep⟩ := event.rel h (fun c c' p hc hc' hb => by
        obtain ⟨_, eq, proj⟩ := h.thr hc
        rw [(Prod.mk.inj (Option.some.inj (hc'.symm.trans eq))).1, proj]
        exact head_img τ hb)
      exact ⟨v, path.tail (.mk (h.fitsAt fit) step' fresh), keep⟩


omit [Nominal A X] [Nominal A Y] in
/-- Return projection commutes with a whole pass, including its exact
knowledge update. It needs no support condition on the map. -/
theorem project_pass {g g' : Part A W F} {a b : Core A S W F (Y ⊕ X)}
    {l : Line A W F (Y ⊕ X)} {σ : Cfg A S W F (Y ⊕ Z)}
    (h : Pass M sem a g l b g') (rel : PRel (Img τ) (ImgX τ) a.2 σ) :
    ∃ t, Pass M sem (a.1, σ) g ⟨l.made, l.learnt, mapLabel (Sum.map id τ) l.label, l.outside⟩
      (b.1, t) g' ∧ PRel (Img τ) (ImgX τ) b.2 t := by
  obtain ⟨r, z, walk, fit, mv, fit', fresh, names⟩ := h
  obtain ⟨u, path, keep⟩ := stretch walk rel
  obtain ⟨k, v, move, next, label⟩ := mv.rel keep
  have eq : k = mapLabel (Sum.map id τ) l.label := by
    generalize l.label = e at label ⊢
    cases label with
    | quiet => rfl
    | node => rfl
    | cont _ _ _ h => rw [h]; rfl
  subst k
  exact ⟨v, ⟨_, z, path, keep.fitsAt fit, move, next.fits_iff.mpr fit', fresh, names⟩, next⟩

omit [Nominal A X] [Nominal A Y] in
/-- A coherent open run for the projected script. The pool relation
holds for every live thread, outbox and token at every boundary. -/
theorem Trace.project {E : Pool.Env A W F (Y ⊕ X)} {w : Script A W F (Y ⊕ X)}
    {xs : ℕ → Core A S W F (Y ⊕ X)} {q : ℕ → E.Q} {σ : Cfg A S W F (Y ⊕ Z)}
    (h : Trace M sem E w xs q) (start : PRel (Img τ) (ImgX τ) (xs 0).2 σ) :
    ∃ ys : ℕ → Core A S W F (Y ⊕ Z), (ys 0).2 = σ ∧
      (∀ i, (ys i).1 = (xs i).1 ∧ PRel (Img τ) (ImgX τ) (xs i).2 (ys i).2) ∧
      ∀ i, Pass M sem (ys i) (w.frame i) ((project (Sum.map id τ) w).line i)
        (ys (i+1)) (w.frame (i+1)) := by
  let R := fun i => {v // PRel (Img τ) (ImgX τ) (xs i).2 v}
  have one (i) (u : R i) : ∃ v : R (i+1), Pass M sem ((xs i).1, u.val) (w.frame i)
      ((ScriptOffers.project (Sum.map id τ) w).line i) ((xs (i+1)).1, v.val) (w.frame (i+1)) := by
    obtain ⟨t, mv, rel⟩ := project_pass (h.pass i) u.property
    exact ⟨⟨t, rel⟩, mv⟩
  choose step ok using one
  let vs : ∀ i, R i := Nat.rec ⟨σ, start⟩ step
  exact ⟨fun i => ((xs i).1, (vs i).val), rfl, fun i => ⟨rfl, (vs i).property⟩, fun i => ok i (vs i)⟩

end SSA.ScriptOffers.Proofs
