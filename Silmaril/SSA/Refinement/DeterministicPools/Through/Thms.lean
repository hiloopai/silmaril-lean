module

public import Silmaril.SSA.Refinement.DeterministicPools.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolShows.Thms
import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Through

/-! Prescribed base completions for Neel Krishnaswami's §7.14 (T1).
See the [guide](../../../../../docs/ssa/ssa-v2/comparisons/deterministic-through.md). -/

public section

universe u

namespace SSA.Refinement.DeterministicPools

open Nom Pool
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F} {b : Tree S.R X}

variable (hw : NomSepAlg.W1 A W) (hm : Machine.Acts M.PersAct b) (he : M.Equivariant)
  (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hw hm hi hs in
/-- An interactive completion entails an exit of the base body on its owned world.
Only actions occurring in the tree must be persistent. -/
theorem exit_of_interaction (hb : Supports (↑D : Set A) b) (nf : ¬ M.Faults b p.1)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t b.thrF p o) (E.part q))
    {σ : Cfg A S W F X} {q' : E.Q} (endRun : Ends M sem E D (Cfg.one T t b.thrF p o) q σ q') :
    ∃ B x h, M.Exits b p.1 B x h :=
  Proofs.exit_of_interaction hw hm hi hs hb nf st fit endRun

omit [∀ k, Nominal A (S.Arg k)] in
/-- Totality supplies an autonomous clean return for the lifted base tree. -/
theorem clean_of_total (total : NoFault.RunTotal M sem Set.univ (fun _ => ∅) D b.thrF p)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t b.thrF p o) (E.part q)) :
    ∃ K z r, (sys M sem E).SReach (D, Cfg.one T t b.thrF p o, q) (K, Cfg.oneRet T t z r o, q) :=
  Proofs.clean_of_total total st fit

include hw hm he hi hs in
/-- Replay beside the original observer from any prescribed autonomous completion. -/
theorem shown_of_solo (hb : Supports (↑D : Set A) b) (one : M.OneOut b p.1)
    (total : NoFault.RunTotal M sem Set.univ (fun _ => ∅) D b.thrF p)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t b.thrF p o) (E.part q))
    {K : Finset A} {σ : Cfg A S W F X}
    (run : (sys M sem E).SReach (D, Cfg.one T t b.thrF p o, q) (K, σ, q))
    (empty : σ.pool.dom = ∅) :
    ShLeB387 M sem E D (D, Cfg.one T t b.thrF p o, q) (K, σ, q) :=
  Proofs.shown_of_solo hw hm he hi hs hb one total st fit run empty

end SSA.Refinement.DeterministicPools
