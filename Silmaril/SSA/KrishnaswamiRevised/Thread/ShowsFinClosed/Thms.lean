module

public import Silmaril.SSA.Krishnaswami.Thread.ShowsFinClosed.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolAdequacy.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.ShowsFinClosed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/ShowsFinClosed.lean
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

/-- **The exits of a closed program, from the finite half of the order.**  Let `c` and `c'` be safe
with the part `(h, ∅)`, knowing the names of `h` and of `g`, and let each of the two pools have the
ends of the other.  From the state `h · g`, the scheduler has the same outcomes `νB. (x, w')` of
the runs that exit on the two, and no run of either faults. -/
theorem exitsTo_closed_of_showsFinRev [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRetRev M sem D c' ((h, emp) : Part 𝔸 W Fml))
    (h1 : ShowsFinS M sem (fun _ => ∅) D c c' ((h, emp) : Part 𝔸 W Fml))
    (h2 : ShowsFinS M sem (fun _ => ∅) D c' c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    (∀ o, M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
        M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o) ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c'))) w :=
  proof_exitsTo_closed_of_showsFinRev hE hI hW1 hs hs' h1 h2 hh hg hj

/-- The same, said of `out`: neither `out` is a fault, and the two have the same outcomes of the
runs that exit.  The outcome `⊥` may be in one of them only. -/
theorem out_exits_closed_of_showsFinRev [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRetRev M sem D c' ((h, emp) : Part 𝔸 W Fml))
    (h1 : ShowsFinS M sem (fun _ => ∅) D c c' ((h, emp) : Part 𝔸 W Fml))
    (h2 : ShowsFinS M sem (fun _ => ∅) D c' c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    ∃ O O', M.withSched.out (run (St.init (Tree.forget c))) w = some O ∧
      M.withSched.out (run (St.init (Tree.forget c'))) w = some O' ∧
      ∀ r : Res 𝔸 (X × W), some r ∈ O ↔ some r ∈ O' :=
  proof_out_exits_closed_of_showsFinRev hE hI hW1 hs hs' h1 h2 hh hg hj

end Pool

end SSA
