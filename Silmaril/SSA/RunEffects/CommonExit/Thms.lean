module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
import Silmaril.Proofs.SSA.RunEffects.CommonExit

/-!
# Comparing deterministic base lifts by one nominal exit

New Silmaril result (17 December 2026) for **Neel Krishnaswami**'s
*ssa-v2*, `notes/concurrent/invariant-safety.md` §7 and
`notes/concurrent/refinement.md` §4.5 at
`5681a2c5c2862dfde90b9e54086289850220bc8f`.
See `NOTICES/KrishnaswamiSSA` for attribution.
-/

public section

namespace SSA.Pool

open Nom
open scoped Pointwise ProdAlg

universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {b b' : Tree S.R X} {z : Res A (X × W)}

variable (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
  (h0 : ∀ a w, M.step a w ≠ some ∅)
  (hb : Supports (↑D : Set A) b) (hb' : Supports (↑D : Set A) b')
  (hd : M.Det b {p.1}) (hd' : M.Det b' {p.1})
  (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF b) p)
  (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF b') p)
  (hx : M.ExitsTo b p.1 z) (hx' : M.ExitsTo b' p.1 z)

include hw hp he hi hs h0 hb hb' hd hd' hv hv' hx hx'

/-- A shared nominal value and final machine state determine all five
pool observations of deterministic base lifts, in both directions.
The two exits may use different private names. -/
theorem EquivRet.of_common_exit :
    EquivRet M sem D (Tree.thrF b) (Tree.thrF b') p :=
  RunEffects.CommonExit.equivRet hw hp he hi hs h0 hb hb' hd hd' hv hv' hx hx'

/-- Refine one deterministic base witness by another at the original
reservation, without comparing either tree on runs as a premise. -/
theorem LeRet.of_common_exit :
    LeRet M sem D (Tree.thrF b) (Tree.thrF b') p :=
  (EquivRet.of_common_exit hw hp he hi hs h0 hb hb' hd hd' hv hv' hx hx').1

end SSA.Pool
