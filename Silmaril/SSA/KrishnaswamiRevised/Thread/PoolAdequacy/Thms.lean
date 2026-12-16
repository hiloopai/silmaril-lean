module

public import Silmaril.SSA.Krishnaswami.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed6.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBeside.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnframe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolAdequacy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolAdequacy.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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

/-- **(D13) (b), the results, from the ends alone.**  If both trees are safe with the part `k` and
the pool of `c'` has the ends of the pool of `c`, each outcome of a run of the scheduler on `c`
that exits is an outcome of a run of the scheduler on `c'`. -/
theorem ShowsFinS.exitsTo_closedRev (hE : M.Equivariant) (hI : M.NoInvent)
    {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {s : Finset 𝔸} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k) (hs' : M.SafeDRev sem Q' (fun _ => ∅) D c' k)
    (hsh : ShowsFinS M sem (fun _ => ∅) s c c' k) (hsD : s ⊆ D)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o :=
  ShowsFinS.proof_exitsTo_closedRev hE hI hs hs' hsh hsD hF ht₀ hg hk ho

/-- **(D13) (b), the results.**  If `c ≤ c'` at the part `k`, each outcome of a run of the scheduler on
`c` that exits is an outcome of a run of the scheduler on `c'`.  It is `ShowsFinS.exitsTo_closedRev`:
only the clause `ends` of the order is used. -/
theorem LeSRev.exitsTo_closed (hE : M.Equivariant) (hI : M.NoInvent)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : LeRev M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o :=
  LeSRev.proof_exitsTo_closed hE hI hle hF ht₀ hg hk ho

/-- **(D13) (b), divergence.**  If `c ≤ c'` at the part `k` and a run of the scheduler on `c`
diverges, a run of the scheduler on `c'` diverges. -/
theorem LeSRev.diverges_closed (hE : M.Equivariant)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : LeRev M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    (hd : M.withSched.Diverges (run (St.init (Tree.forget c))) w) :
    M.withSched.Diverges (run (St.init (Tree.forget c'))) w :=
  LeSRev.proof_diverges_closed hE hle hF ht₀ hg hk hd

/-- **(K5) for a closed program.**  A tree that is safe with the part `(h, ∅)`, and does not stop its
thread, has no run of the scheduler from `h · g` that faults. -/
theorem safeD_not_faultsRev [Nonempty Fml] (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {h g₀ : W} (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hj : Join h g₀ w) : ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w :=
  proof_safeD_not_faultsRev hE hW1 hs hh hj

/-- **(D13) (b).**  Let `c ≤ c'` at the part `(h, ∅)`, knowing the names of `h` and of `g`.  From the
state `h · g`, neither `out` of the scheduler is a fault, and each outcome of the scheduler on `c`,
the outcome `νB. (x, w')` of a run that exits or `⊥`, is an outcome of the scheduler on `c'`. -/
theorem LeRev.out_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hle : LeRev M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    ∃ O O', M.withSched.out (run (St.init (Tree.forget c))) w = some O ∧
      M.withSched.out (run (St.init (Tree.forget c'))) w = some O' ∧ O ⊆ O' :=
  LeRev.proof_out_closed hE hI hW1 hle hh hg hj

/-- **(D13) (b), for `≃`.**  If `c ≃ c'` at the part `(h, ∅)` then, from the state `h · g`, the scheduler
has the same `out` on the two, and it is not a fault. -/
theorem EquivRev.out_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (heq : EquivRev M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    M.withSched.out (run (St.init (Tree.forget c))) w =
        M.withSched.out (run (St.init (Tree.forget c'))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w :=
  EquivRev.proof_out_closed hE hI hW1 heq hh hg hj

end Pool

end SSA
