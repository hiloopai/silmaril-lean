module

public import Silmaril.SSA.Krishnaswami.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.ShowsFinClosed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/ShowsFinClosed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The exits of a closed program, from the finite half of the order of pools ((D13) (b))

`Thread/PoolAdequacy.lean` reads `out` of the scheduler on a closed program off the order of pools:
the outcomes of the runs that exit off its clause `ends`, and `⊥` off its clause `divAt`.  Here is
the half that needs only the finite half of the order (`ShowsFinS`, the clauses `ends` and
`covers`), which is what equality at a type gives for all thread trees
(`Machine.TEq.showsFin`).

* `ShowsFinS.exitsTo_closed`: if the pool of `c'` has the ends of the pool of `c`, each outcome of a
  run of the scheduler on `c` that exits is one of `c'`.  It is the proof of `LeS.exitsTo_closed`,
  which uses no other clause.
* `exitsTo_closed_of_showsFin`: for two trees that are safe with the part `(h, ∅)` and whose pools
  have the same ends: from `h · g`, the scheduler has the same outcomes of the runs that exit on the
  two, and no run of either faults.
* `out_exits_closed_of_showsFin`: the same said of `out`: neither is a fault, and the two have the
  same outcomes other than `⊥`.

Nothing is said of `⊥`: one of the two may have a run that diverges when the other has none.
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

/-- **(D13) (b), the results, from the ends alone.**  If both trees are safe with the part `k` and
the pool of `c'` has the ends of the pool of `c`, each outcome of a run of the scheduler on `c`
that exits is an outcome of a run of the scheduler on `c'`. -/
theorem ShowsFinS.exitsTo_closed (hE : M.Equivariant) (hI : M.NoInvent)
    {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {s : Finset 𝔸} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeD sem Q (fun _ => ∅) D c k) (hs' : M.SafeD sem Q' (fun _ => ∅) D c' k)
    (hsh : ShowsFinS M sem (fun _ => ∅) s c c' k) (hsD : s ⊆ D)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o :=
  ShowsFinS.proof_exitsTo_closed hE hI hs hs' hsh hsD hF ht₀ hg hk ho

/-- **The exits of a closed program, from the finite half of the order.**  Let `c` and `c'` be safe
with the part `(h, ∅)`, knowing the names of `h` and of `g`, and let each of the two pools have the
ends of the other.  From the state `h · g`, the scheduler has the same outcomes `νB. (x, w')` of
the runs that exit on the two, and no run of either faults. -/
theorem exitsTo_closed_of_showsFin [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hs : SafeRet M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRet M sem D c' ((h, emp) : Part 𝔸 W Fml))
    (h1 : ShowsFinS M sem (fun _ => ∅) D c c' ((h, emp) : Part 𝔸 W Fml))
    (h2 : ShowsFinS M sem (fun _ => ∅) D c' c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    (∀ o, M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
        M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o) ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c'))) w :=
  proof_exitsTo_closed_of_showsFin hE hI hW1 hs hs' h1 h2 hh hg hj

/-- The same, said of `out`: neither `out` is a fault, and the two have the same outcomes of the
runs that exit.  The outcome `⊥` may be in one of them only. -/
theorem out_exits_closed_of_showsFin [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hs : SafeRet M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRet M sem D c' ((h, emp) : Part 𝔸 W Fml))
    (h1 : ShowsFinS M sem (fun _ => ∅) D c c' ((h, emp) : Part 𝔸 W Fml))
    (h2 : ShowsFinS M sem (fun _ => ∅) D c' c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    ∃ O O', M.withSched.out (run (St.init (Tree.forget c))) w = some O ∧
      M.withSched.out (run (St.init (Tree.forget c'))) w = some O' ∧
      ∀ r : Res 𝔸 (X × W), some r ∈ O ↔ some r ∈ O' :=
  proof_out_exits_closed_of_showsFin hE hI hW1 hs hs' h1 h2 hh hg hj

end Pool

end SSA
