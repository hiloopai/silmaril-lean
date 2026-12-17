module

public import Silmaril.SSA.RAOpenRuns.Order.Defs
import Silmaril.Proofs.SSA.RAOpenRuns.Order

/-! Exact comparison with Neel Krishnaswami’s SC order on runs. -/

public section

namespace SSA.RAOpenRuns

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}
variable {R : Over M Mem} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {C : Plan S E} {u : State S E Mem} {x : Base S E}
variable {s D : Finset A} {σ σ' : Cfg A S W F X} {q : E.Q} {h h' : History A Mem}
variable {Sp : Finset A → Set (Part A W F)} {Post : Finset A → Set (X × Part A W F)}
  {T : Tbl A W F} {t : A} {p : Part A W F} {o : Option F} {c c' : Tree (thrSigF A F S).R X}

/-- Every SC observer has the abstract exchange interpretation. -/
theorem external_compatible : Compatible M E (external S E) :=
  Proofs.external_compatible

/-- Exact reachability after forgetting the final history and views. -/
theorem reach_iff (hc : Compatible M E C) (hr : Ready R sem E u) :
    (∃ h, (system R sem E C).Reach u (x, h)) ↔ (sys M sem E).Reach u.1 x :=
  Proofs.reach_iff hc hr

/-- Bottom or infinite internal progress, without further observer moves. -/
theorem div_iff (hc : Compatible M E C) (hr : Ready R sem E u) :
    (system R sem E C).Div u ↔ (sys M sem E).Div u.1 :=
  Proofs.div_iff hc hr

/-- All five observations agree, including the two infinitary clauses. -/
theorem shows_iff (hc : Compatible M E C) (hr : Ready R sem E u) (o : Observation S E) :
    shows R sem E C u o ↔ showsSC M sem E u.1 o :=
  Proofs.shows_iff hc hr o

/-- At a fixed observer, even different current histories give the SC order. -/
theorem poolLe_iff (hc : Compatible M E C) (hr : Ready R sem E ((D, σ, q), h))
    (hr' : Ready R sem E ((D, σ', q), h')) :
    PoolLe R sem E C ((D, σ, q), h) ((D, σ', q), h') ↔ Pool.PoolLeR M sem E D σ σ' q :=
  Proofs.poolLe_iff hc hr hr'

/-- Run validity gives soundness in every fitting named observer. -/
theorem start (hv : ValidRuns M sem Post Sp s c p) (hd : s ⊆ D) (hk : Start E D T t p o q)
    (hs : StopOk sem Sp o) (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hu : Current R D (Cfg.one T t c p o) (E.part q) h) :
    Ready R sem E ((D, Cfg.one T t c p o, q), h) :=
  Proofs.start hv hd hk hs hf hu

/-- The open order with views preserves and reflects the five-clause SC order. -/
theorem leR_iff (R : Over M Mem) : LeR R sem Sp s c c' p ↔ Pool.LeR M sem Sp s c c' p :=
  Proofs.leR_iff R

/-- Replace one thread while all the other threads stay in the open pool.
Both pools must be sound. No threadwise safety proof is needed. -/
theorem replace (hf : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : Compatible M E C) (hr : Ready R sem E ((D, σ, q), h))
    (hr' : Ready R sem E ((D, σ.setThr t c' p, q), h')) (le : LeR R sem Sp s c c' p)
    (hd : s ⊆ D) (ht : σ.pool.val t = some (c, p)) (hs : StopOk sem Sp (σ.tok.val t)) :
    PoolLe R sem E C ((D, σ, q), h) ((D, σ.setThr t c' p, q), h') :=
  (poolLe_iff hc hr hr').mpr (Pool.LeR.poolLeR R.sc_w1 (fun a => (R.sc_localAct a).persAct)
    R.sc_equivariant R.sc_noInvent hf ((leR_iff R).mp le) hd ht hr.known hr.sound hr'.sound hs)

end SSA.RAOpenRuns
