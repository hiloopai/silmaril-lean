module

public import Silmaril.SSA.NamedRunScripts.Realization.Thms
import Silmaril.Proofs.SSA.NamedRunScripts.Runs

/-! Relating the (T1) environment to the SC tests of a pool run. -/

public section

namespace SSA.NamedRunScripts

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A}
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s : Core A S W F X} {v : Finset A × Cfg A S W F X × Cursor A W F}

/-- Beside any pool, the fully equivariant observer and the test fixing
D reach exactly the same endpoints from the literal start. This includes
scheduler knowledge, arbitrary prefixes and trailing selected steps. -/
theorem reach_test_iff :
    (sys M sem (observer w D)).Reach (s.withEnv (w.atPos D 0)) v ↔
      (sys M sem (w.test D)).Reach (s.withEnv (w.atPos D 0)) v :=
  Proofs.reach_test_iff

/-- At every such endpoint the two observers allow identical moves,
including the learnt names. Pool steps and bottom agree by definition. -/
theorem move_at_reach (h : (sys M sem (observer w D)).Reach (s.withEnv (w.atPos D 0)) v)
    {B N : Finset A} {l : MvLbl A W F X} {b : Bool} {y : Cursor A W F} :
    (observer w D).move v.2.2 B N l b y ↔ (w.test D).move v.2.2 B N l b y :=
  Proofs.move_at_reach h

/-- On words and streams even the same sequence of permutations works.
The start and cursor agreement already enforce the old test's restriction. -/
theorem play_test_iff {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}
    (down : ∀ i, w.active (i+1) → w.active i) :
    Play M sem w D (fun _ => True) xs ps ↔
      Play M sem w D (fun π => ∀ a ∈ D, π a = a) xs ps :=
  Proofs.play_test_iff down

/-- Infinite marked runs from the literal start coincide, with no bound
on the total set of names or the number of intervening pool steps. -/
theorem inf_test_iff :
    (sys M sem (observer w D)).Inf (s.withEnv (w.atPos D 0)) ↔
      (sys M sem (w.test D)).Inf (s.withEnv (w.atPos D 0)) :=
  Proofs.inf_test_iff

variable [∀ k, Nominal A (S.Arg k)]

/-- Use the five clauses of the order at any renamed cursor of a visible
prefix. The scheduler may know more than the observer. The fit must be
checked against the actual renamed frame at this cut. -/
theorem order_at (hv : Visible w D) {i : ℕ} (live : ∀ k < i, w.active k)
    {π : FinPerm A} {d H : Finset A} {T : Tbl A W F} {a : A} {o : Option F}
    {c c' : Tree (thrSigF A F S).R X} {p : Part A W F} {Sp : Finset A → Set (Part A W F)}
    (h : LeR M sem Sp d c c' p) (hd : d ⊆ H) (ha : a ∈ H) (ht : Supports (↑H : Set A) T)
    (hp : supp p ⊆ H) (ho : ∀ f, o = some f → supp f ⊆ H) (hs : StopOk sem Sp o)
    (seen : (w.seen D i).map π.toEmbedding ⊆ H) (fit : Fits sem (Cfg.one T a c p o) (π • w.frame i)) :
    PoolLeR M sem (observer w D) H (Cfg.one T a c p o) (Cfg.one T a c' p o)
      (π • w.atPos D i) :=
  Proofs.order_at hv live h hd ha ht hp ho hs seen fit

end SSA.NamedRunScripts
