module

public import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolResumeMerge.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolSeq.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolShows.Thms
import Silmaril.Proofs.SSA.DeterministicDoneBind.Replay

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {d : Z → Tree (thrSigF A F S).R Y} {G D K : Finset A}

/-- An empty endpoint of the split simulation reassembles uniquely, also after renaming. -/
theorem end_merge {I : Finset A × Cfg A S W F Y × E.Q → Prop}
    {u u' : Finset A × Cfg A S W F Y × E.Q}
    {v v' : Finset A × Cfg A S W F Z × (Cfg A S W F Y × Part A W F × E.Q)}
    (fr : FRelOf sem E I d u v) (br : BRel sem E d v' u') (he : u.2.1.pool.dom = ∅)
    (π : FinPerm A) (eq : π • v'.2 = v.2) : π • u'.2 = u.2 :=
  Proofs.end_merge fr br he π eq

variable {u w : Finset A × Cfg A S W F Y × E.Q}
  {v v' : Finset A × Cfg A S W F Z × (Cfg A S W F Y × Part A W F × E.Q)}

/-- Transport either an observer test or an empty-pool test across the two readings. -/
theorem finite_resume (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a)
    (fr : FRelOf sem E (Sound M sem E) d u v)
    (br : BRel sem E d v' w)
    (h : ShLeB387 M sem (E.resume M sem d fun _ => False) G v v')
    {Φ : Cfg A S W F Y × E.Q → Prop} (hΦ : Shown Φ false)
    (hf : (sys M sem E).Fin (fun x => Φ x.2) false u) :
    (sys M sem E).Fin (fun x => UpTo G Φ x.2) false w :=
  Proofs.finite_resume hW hP fr br h hΦ hf

/-- Transport marked infinite runs with continuation steps unmarked. -/
theorem infinite_resume (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a)
    (fr : FRelOf sem E (Sound M sem E) d u v)
    (br : BRel sem E d v' w)
    (h : ShLeB387 M sem (E.resume M sem d fun _ => False) G v v')
    (hi : (sys M sem E).Inf u) : (sys M sem E).Inf w :=
  Proofs.infinite_resume hW hP fr br h hi

/-- Transport divergence at an orbit-closed set of halted observer states. -/
theorem divergent_resume (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a)
    (B : E.Q → Prop) (hinv : ∀ π : FinPerm A, (∀ a ∈ G, π a = a) → ∀ q, B (π • q) → B q)
    (fr : FRelOf sem E (Sound M sem E) d u v) (br : BRel sem E d v' w)
    (h : ShLeB387 M sem (E.resume M sem d B) G v v')
    (hmk : ∀ q b n l q', ¬ E.move q b n l true q')
    (halt : ∀ q, B q → ∀ b n l acc q', ¬ E.move q b n l acc q')
    {u' : Finset A × Cfg A S W F Y × E.Q} (hr : (sys M sem E).Reach u u')
    (hb : B u'.2.2) (hd : (sys M sem E).Div u') :
    ∃ w', (sys M sem E).Reach w w' ∧ B w'.2.2 ∧ (sys M sem E).Div w' :=
  Proofs.divergent_resume hW hP B hinv fr br h hmk halt hr hb hd

end SSA.Pool.DoneBind
