module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidStart.lean
   Revision 952a19cc2f180390b1094bccffd6788e76e9a6da.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
/-- Whether a part has a start does not depend on the names known. -/
theorem HasStart.any (h : HasStart S X sem D p) : HasStart S X sem D' p :=
  (h.more D').mono Finset.subset_union_right

/-- **At a part with no start every tree is valid on runs**, of those that the names known support:
no pool of one thread with the part fits. -/
theorem ValidRuns.of_not_hasStart (h : ¬ HasStart S X sem D p) (hc : Supports (↑D : Set 𝔸) c) :
    ValidRuns M sem Post Sp D c p :=
  ⟨hc, fun _ _ _ _ _ _ _ hD hK _ hF => (h (HasStart.of_start hD hK hF)).elim⟩

/-- **A `ret x` that is valid on runs at a part with a start has its result in the postcondition**,
knowing some names that have `D`: `LeRet.mem_post` at `ret x ≤ ret x`. -/
theorem ValidRuns.ret_mem_of_hasStart {x : X} (hs : HasStart S X sem D p)
    (h : ValidRuns M sem Post (fun _ => ∅) D (Tree.ret x) p) : ∃ D', D ⊆ D' ∧ (x, p) ∈ Post D' :=
  LeRet.mem_post hs (LeR.refl (h.conseq (fun _ _ _ => trivial) fun _ => subset_rfl)) h

end Pool

end SSA
