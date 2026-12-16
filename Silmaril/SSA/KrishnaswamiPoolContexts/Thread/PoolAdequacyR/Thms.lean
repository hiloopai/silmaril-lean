module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdequacyR.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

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

/-- **The deadlocks of a closed program.**  If `c ≤ c'` on runs at the part `k`, both safe, and a run of
the scheduler on `c` is blocked, then a run of the scheduler on `c'` is blocked, if none faults.  For
a machine none of whose actions is blocked. -/
theorem LeR.blocked_closed (hE : M.Equivariant) (hnb : ∀ a w, M.step a w ≠ some ∅)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : LeRet M sem D c c' k)
    (hs : SafeRetRev M sem D c k) (hs' : SafeRetRev M sem D c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    (hnf : ¬ M.withSched.Faults (run (St.init (Tree.forget c'))) w)
    (hb : M.withSched.Blocked (run (St.init (Tree.forget c))) w) :
    M.withSched.Blocked (run (St.init (Tree.forget c'))) w :=
  LeR.proof_blocked_closed hE hnb hle hs hs' hF ht₀ hg hk hnf hb

/-- **(P6) for `out⁺`.**  Let `c ≤ c'` on runs at the part `(h, ∅)`, both safe, knowing the names of `h`
and of `g`.  From the state `h · g`, neither `out⁺` of the scheduler is a fault, and each outcome of the
scheduler on `c`, the outcome `νB. (x, w')` of a run that exits, `⊥` or `stuck`, is an outcome of the
scheduler on `c'`.  For a machine none of whose actions is blocked. -/
theorem LeRet.outPlus_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {h g₀ : W}
    (hle : LeRet M sem D c c' ((h, emp) : Part 𝔸 W Fml))
    (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRetRev M sem D c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    OutLe (M.withSched.outPlus (run (St.init (Tree.forget c))) w)
      (M.withSched.outPlus (run (St.init (Tree.forget c'))) w) :=
  LeRet.proof_outPlus_closed hE hI hW1 hnb hle hs hs' hh hg hj

/-- **(P6) for `out⁺`, for `≃`.**  If `c ≃ c'` on runs at the part `(h, ∅)`, both safe, then from the state
`h · g` the scheduler has the same `out⁺` on the two, and it is not a fault. -/
theorem EquivRet.outPlus_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {h g₀ : W}
    (heq : EquivRet M sem D c c' ((h, emp) : Part 𝔸 W Fml))
    (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRetRev M sem D c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    M.withSched.outPlus (run (St.init (Tree.forget c))) w =
        M.withSched.outPlus (run (St.init (Tree.forget c'))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w :=
  EquivRet.proof_outPlus_closed hE hI hW1 hnb heq hs hs' hh hg hj

section Holes

variable {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H}

/-- **(P6) with holes, for `out⁺`, with `≤`.**  If `r` and `r'` have the types of the holes and
`r k γ ≤ r' k γ` on runs at each part of the precondition of each hole, then `r ≲ r'` by programs with
holes, for `out⁺`. -/
theorem Fill.ctxLeR [Nonempty Fml] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (hle : Fill.LeR M sem ty sr r r') : Fill.CtxLeR M sem ty sr r r' :=
  Fill.proof_ctxLeR hW hM hE hI hnb hsem hr hr' hle

/-- **(P6) with holes, for `out⁺`.**  If `r` and `r'` have the types of the holes and `r k γ ≃ r' k γ` on runs
at each part of the precondition of each hole, then `r ≅ r'` for `out⁺`: no program with holes that is
safe at the types tells them apart, by its results, its divergence or its deadlocks. -/
theorem Fill.ctxEqR [Nonempty Fml] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (heq : Fill.EquivR M sem ty sr r r') : Fill.CtxEqR M sem ty sr r r' :=
  Fill.proof_ctxEqR hW hM hE hI hnb hsem hr hr' heq

end Holes

end Pool

end SSA
