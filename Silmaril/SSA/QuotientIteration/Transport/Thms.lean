module

public import Silmaril.SSA.QuotientIteration.Laws.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms
import Silmaril.Proofs.SSA.QuotientIteration.Transport

/-!
# Uniformity on safe pool classes under name retention

These new results use Neel Krishnaswami's [pool comparisons](../../../../docs/ssa/guides/ssa-pool-comparison.md)
in *SSA v2*. The premises compare actual classes, independently of the chosen representatives.
-/

public section

namespace Silmaril.SSA.QuotientIteration.Arrow

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable (H : Hypotheses M sem) {f : Arrow M sem X (Y ⊕ X)} {g : Arrow M sem Z (Y ⊕ Z)}
    {a : X → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ X)}
    {b : Z → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ Z)}
    {t : Z → X} {ht : FsFun 𝔸 t} {s : Finset 𝔸}
    {J₀ : Set (Z × Part 𝔸 W F)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W F)}

/-- For any supported state map, the target loop refines the source for
all four tests. The source refines the target for termination and finite
coverage. This holds for any safe lifts, at all parts and all extensions
of one finite set of known names. -/
theorem dagger_compare (ha : Lift f.run a) (hb : Lift g.run b)
    (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z) (z : Z) :
    ∃ D, ∀ p, Pool.Le M sem D (FsTree.dagger a (t z)).val (FsTree.dagger b z).val p ∧
      Pool.ShowsFinS M sem (fun _ => ∅) D (FsTree.dagger b z).val (FsTree.dagger a (t z)).val p :=
  QuotientIteration.Proofs.dagger_compare H ha hb sq z

/-- Use the original typed comparison hypotheses at a supported invariant.
A legal empty-part start suffices to identify all-parts classes. -/
theorem dagger_of_invariant (ha : Lift f.run a) (hb : Lift g.run b)
    (U : Pool.UnifHyp M sem (Machine.namesPost J₀) J' s (fun z => (b z).val) (fun x => (a x).val) t)
    (stable : ∀ π : FinPerm 𝔸, (∀ i ∈ s, π i = i) → ∀ z p, (z, p) ∈ J₀ → (π • z, π • p) ∈ J₀)
    (names : Pool.KeepsNames s J₀ t)
    (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z)
    (z : Z) (initial : (z, emp) ∈ J₀) :
    (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z :=
  QuotientIteration.Proofs.dagger_of_invariant H ha hb U stable names sq z initial

/-- The release precision condition of the revised comparison implies the pinned one. -/
theorem dagger_of_invariant_rev (ha : Lift f.run a) (hb : Lift g.run b)
    (U : Pool.UnifHypRev M sem (Machine.namesPost J₀) J' s (fun z => (b z).val) (fun x => (a x).val) t)
    (stable : ∀ π : FinPerm 𝔸, (∀ i ∈ s, π i = i) → ∀ z p, (z, p) ∈ J₀ → (π • z, π • p) ∈ J₀)
    (names : Pool.KeepsNames s J₀ t)
    (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z)
    (z : Z) (initial : (z, emp) ∈ J₀) :
    (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z :=
  dagger_of_invariant H ha hb U.toPinned stable names sq z initial

/-- Only the source lift needs a stronger postcondition. Its feedback
must preserve an invariant that accounts for discarded names. -/
theorem dagger_of_preserved (ha : Lift f.run a) (hb : Lift g.run b)
    (stable : ∀ π : FinPerm 𝔸, (∀ i ∈ s, π i = i) → ∀ z p, (z, p) ∈ J₀ → (π • z, π • p) ∈ J₀)
    (names : Pool.KeepsNames s J₀ t)
    (step : ∀ (D : Finset 𝔸) z p, s ⊆ D → Supports (↑D : Set 𝔸) z →
      Supports (↑D : Set 𝔸) (b z).val → (z, p) ∈ J₀ →
      M.SafeD sem (fun _ => sumPost Set.univ J₀) (fun _ => ∅) D (b z).val p)
    (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z)
    (z : Z) (initial : (z, emp) ∈ J₀) :
    (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z :=
  QuotientIteration.Proofs.dagger_of_preserved H ha hb stable names step sq z initial

/-- A sufficient condition independent of representatives. For all
states, names discarded by the map belong to one finite parameter set. -/
theorem dagger_keepsNames (names : Pool.KeepsNames (W := W) (Fml := F) s Set.univ t)
    (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z) (z : Z) :
    (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z :=
  QuotientIteration.Proofs.dagger_keepsNames H names sq z

/-- In particular, arbitrary maps out of a discrete state space are allowed. -/
theorem dagger_discrete (discrete : ∀ (π : FinPerm 𝔸) (z : Z), π • z = z)
    (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z) (z : Z) :
    (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z :=
  dagger_keepsNames H (s := ∅) (fun i _ _ => supp_subset (fun π _ => discrete π i)) sq z

end Silmaril.SSA.QuotientIteration.Arrow
