module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
public import Silmaril.SSA.Krishnaswami.Thread.World.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolAdequacy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolAdequacy.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Adequacy of the order of pools for closed programs ((D13) (b))

`Thread/PoolClosed6.lean` has (P5): the outcomes of the scheduler are read off what the pool of the one
thread shows beside the environment that does not move.  Here the order of pools is used at that
environment.

* `LeS.exitsTo_closed`, `LeS.diverges_closed`: if `c ≤ c'` at the part `k`, each outcome of a run of
  the scheduler on `c` that exits is one of `c'`, and the scheduler diverges on `c'` if it does on
  `c`.  For any part `k` whose pool fits, and for a thread that may stop with any parts.
* `safeD_not_faults`: a tree that is safe with a part with no token, and does not stop its thread,
  has no run of the scheduler that faults, in any frame.  This is (K5), from `run_triple_safeT`.
* `Le.out_closed`: **(D13) (b).**  If `c ≤ c'` at the part `(h, ∅)` then, from `h · g`, neither `out` is a
  fault, and `out` of the scheduler on `c` is included in `out` of the scheduler on `c'`.
  `Equiv.out_closed`: for `≃` the two are equal.

`out` (`Run/Defs.lean`) has the outcome `νB. (x, w')` of each run that exits, `⊥` if a run diverges,
or it is a fault.  A run that is blocked is in no `out`, so nothing is said of deadlock: the order of
pools does not see it.  The outcomes are up to the names bound, as in (P5).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {w : W} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

/-- The names of the whole of the pool of a closed program are known, if those of `g`, the id of
the thread and those of its part are. -/
theorem supp_whole_closed {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hc : Supports (↑D : Set 𝔸) c)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) : supp w ⊆ D :=
  proof_supp_whole_closed hc hF ht₀ hg hk

/-- The ids of the run tokens of the whole of the pool of a closed program are known, if the names
of `g`, the id of the thread and the names of its part are. -/
theorem runs_whole_closed {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hc : Supports (↑D : Set 𝔸) c)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) : τ.2.2.dom ⊆ D :=
  proof_runs_whole_closed hc hF ht₀ hg hk

/-- **(D13) (b), the results.**  If `c ≤ c'` at the part `k`, each outcome of a run of the scheduler on
`c` that exits is an outcome of a run of the scheduler on `c'`. -/
theorem LeS.exitsTo_closed (hE : M.Equivariant) (hI : M.NoInvent)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : Le M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o :=
  LeS.proof_exitsTo_closed hE hI hle hF ht₀ hg hk ho

/-- **(D13) (b), divergence.**  If `c ≤ c'` at the part `k` and a run of the scheduler on `c`
diverges, a run of the scheduler on `c'` diverges. -/
theorem LeS.diverges_closed (hE : M.Equivariant)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : Le M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    (hd : M.withSched.Diverges (run (St.init (Tree.forget c))) w) :
    M.withSched.Diverges (run (St.init (Tree.forget c'))) w :=
  LeS.proof_diverges_closed hE hle hF ht₀ hg hk hd

/-- **(K5) for a closed program.**  A tree that is safe with the part `(h, ∅)`, and does not stop its
thread, has no run of the scheduler from `h · g` that faults. -/
theorem safeD_not_faults [Nonempty Fml] (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {h g₀ : W} (hs : SafeRet M sem D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hj : Join h g₀ w) : ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w :=
  proof_safeD_not_faults hE hW1 hs hh hj

/-- `out` of the scheduler on a tree that does not fault. -/
theorem out_eq_some {c₀ : Tree (schedSig 𝔸 S).R X}
    (hf : ¬ M.withSched.Faults c₀ w) :
    M.withSched.out c₀ w = some {o | (∃ r, M.withSched.ExitsTo c₀ w r ∧ o = some r) ∨
      (M.withSched.Diverges c₀ w ∧ o = none)} :=
  proof_out_eq_some hf

/-- **(D13) (b).**  Let `c ≤ c'` at the part `(h, ∅)`, knowing the names of `h` and of `g`.  From the
state `h · g`, neither `out` of the scheduler is a fault, and each outcome of the scheduler on `c`,
the outcome `νB. (x, w')` of a run that exits or `⊥`, is an outcome of the scheduler on `c'`. -/
theorem Le.out_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hle : Le M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    ∃ O O', M.withSched.out (run (St.init (Tree.forget c))) w = some O ∧
      M.withSched.out (run (St.init (Tree.forget c'))) w = some O' ∧ O ⊆ O' :=
  Le.proof_out_closed hE hI hW1 hle hh hg hj

/-- **(D13) (b), for `≃`.**  If `c ≃ c'` at the part `(h, ∅)` then, from the state `h · g`, the scheduler
has the same `out` on the two, and it is not a fault. -/
theorem Equiv.out_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (heq : Equiv M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    M.withSched.out (run (St.init (Tree.forget c))) w =
        M.withSched.out (run (St.init (Tree.forget c'))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w :=
  Equiv.proof_out_closed hE hI hW1 heq hh hg hj

end Pool

end SSA
