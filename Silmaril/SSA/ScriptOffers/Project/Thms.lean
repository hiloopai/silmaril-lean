module

public import Silmaril.SSA.ScriptOffers.Trace.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Choice.Thms
import Silmaril.Proofs.SSA.ScriptOffers.Project

/-! Project the results of an open source batch without discarding its children. -/

public section

namespace SSA.ScriptOffers

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X Y : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [Nominal A Y]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]

variable {Z : Type u} {τ : X → Z}
  {M : Machine A S W} {sem : F → Set (Part A W F)}

omit [Nominal A X] [Nominal A Y] in
/-- Return projection commutes with a whole pass, including its exact
knowledge update. It needs no support condition on the map. -/
theorem project_pass {g g' : Part A W F} {a b : Core A S W F (Y ⊕ X)}
    {l : Line A W F (Y ⊕ X)} {σ : Cfg A S W F (Y ⊕ Z)}
    (h : Pass M sem a g l b g') (rel : PRel (Img τ) (ImgX τ) a.2 σ) :
    ∃ t, Pass M sem (a.1, σ) g ⟨l.made, l.learnt, mapLabel (Sum.map id τ) l.label, l.outside⟩
      (b.1, t) g' ∧ PRel (Img τ) (ImgX τ) b.2 t :=
  Proofs.project_pass h rel

omit [Nominal A X] [Nominal A Y] in
/-- A coherent open run for the projected script. The pool relation
holds for every live thread, outbox and token at every boundary. -/
theorem Trace.project {E : Pool.Env A W F (Y ⊕ X)} {w : Script A W F (Y ⊕ X)}
    {xs : ℕ → Core A S W F (Y ⊕ X)} {q : ℕ → E.Q} {σ : Cfg A S W F (Y ⊕ Z)}
    (h : Trace M sem E w xs q) (start : PRel (Img τ) (ImgX τ) (xs 0).2 σ) :
    ∃ ys : ℕ → Core A S W F (Y ⊕ Z), (ys 0).2 = σ ∧
      (∀ i, (ys i).1 = (xs i).1 ∧ PRel (Img τ) (ImgX τ) (xs i).2 (ys i).2) ∧
      ∀ i, Pass M sem (ys i) (w.frame i) ((project (Sum.map id τ) w).line i)
        (ys (i+1)) (w.frame (i+1)) :=
  Proofs.Trace.project h start

end SSA.ScriptOffers
