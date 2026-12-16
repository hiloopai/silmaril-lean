module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeTrunc.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolReplace.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolBridgeFin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeFin.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

open Pool in
/-- **(P7), for the finite runs.**  Let `c` and `c'` be equal at a type, for postconditions that grow
with the names known.  Beside every environment with names, what the pool of `c` shows in a finite
run, the pool of `c'` shows: the pools with no thread that a run ends at, and the states of the
environment that a run comes to.

A run of the pool of `c` is a run of the pool of `c` cut at a depth `n`.  The trees cut at `n` are in
the order of pools (`TEqRev.le_trunc`), so the pool of `c'` cut at `n` has such a run; and it is a run of
the pool of `c'`. -/
theorem TEqRev.showsFin (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp D₀ c c' p) :
    ShowsFinS M sem Sp D₀ c c' p :=
  TEqRev.proof_showsFin hW hM hE hI hsem hQ hSp h

open Pool in
/-- **(P7), from the infinite runs.**  Two trees equal at a type make pools that show the same, if
each shows the divergences and the infinite runs of the other: the ends and the finite traces are
`TEqRev.showsFin`, and safety is in `≈_T`. -/
theorem TEqRev.equivS_of_inf (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp D₀ c c' p)
    (hinf : ShowsInfS M sem Sp D₀ c c' p) (hinf' : ShowsInfS M sem Sp D₀ c' c p) :
    EquivSRev M sem Sp D₀ c c' p :=
  TEqRev.proof_equivS_of_inf hW hM hE hI hsem hQ hSp h hinf hinf'

open Pool in
/-- **(P7), for trees of a bounded depth of thread nodes.**  Two trees equal at a type, each of which
is itself cut at the depth `k` (no path has `k` thread nodes with a tree other than `⊥` after them),
make pools that show the same, in the four clauses. -/
theorem TEqRev.equivS_of_depth (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) {k : ℕ} (hc : Tree.trunc k c = c)
    (hc' : Tree.trunc k c' = c') (h : M.TEqRev sem Q Sp D₀ c c' p) : EquivSRev M sem Sp D₀ c c' p :=
  TEqRev.proof_equivS_of_depth hW hM hE hI hsem hQ hSp hc hc' h

end Machine

end SSA
