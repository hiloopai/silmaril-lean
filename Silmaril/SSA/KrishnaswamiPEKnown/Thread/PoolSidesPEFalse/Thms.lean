module

public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolSidesPE.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEFalse

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEFalse.lean
   Revision eacde6ef2bf24484bb990e54ee63f9546111c73c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Veacde6ef.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open _root_.SSA.SC.Pool.Script (Mv)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- **Along a run beside a script** the names known grow, and the history after it is the history
before with records each of which makes names that were not known at the start of the run. -/
theorem Script.reach_recs {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × SHist 𝔸 W Fml X}
    (h : (sys M sem (Env.script G H)).Reach s s') :
    s.1 ⊆ s'.1 ∧ ∃ L : List (SRec 𝔸 W Fml X), s'.2.2.recs = s.2.2.recs ++ L ∧
      ∀ r ∈ L, Disjoint r.made s.1 :=
  Script.proof_reach_recs h

/-- In a run from the pool of one thread at `⊥`, the pool is that thread: it takes no step. -/
theorem sdCut_reach_bot {L : SSA.Pool.Env 𝔸 W Fml X} {π : FinPerm 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {p : Part 𝔸 W Fml} {o : Option Fml} {D : Finset 𝔸} {q : L.Q}
    {v : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : (sdCut M sem L π).Reach ((D, Cfg.one T t ⊥ p o, q), ∅, ∅) v) :
    v.1.2.1.pool = FMap.single t (⊥, p) :=
  proof_sdCut_reach_bot h

/-- **(PE) as stated is false**, at every model with the hypotheses of (PE).  The name `u` is not known
at the start; the environment makes it in a quiet move; the renamed run would have to make `u'`,
which it knows from the start. -/
theorem peOk_false {own : W → Finset 𝔸} (hP : PEHyp M sem own) : ¬ PEOk (X := X) M sem own :=
  proof_peOk_false hP

end SSA.Veacde6ef.SC.Pool
