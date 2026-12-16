module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqEff.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqPoolNoEff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolNoEff.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The equality of pools does not keep the predicates of effects
(notes/concurrent/theorems.md (T4); equations.md 4.12, 4.14)

(T4) (b) at a predicate `π` (`EqSem.KeepsEffAt`) says that of two equal trees the first is `π`-safe
if the second is.  It is what the soundness of `eq-effect` asks of an equality.  The equality of
pools (`EqSem.pool`) does not have it, by two laws of threads that hold of it:

* at `ro` and at `det`, in a model with a precise formula that has a part:
  `let ℓ = newlock[R]; destroy ℓ; ret x` is equal as a pool to `ret x` (`Pool.EquivS.newlock_destroy`),
  which is `π`-safe, and it is not: its first segment ends at `newlock`, whose generator has `nb`
  only (`Pool.EquivS.not_piSafe`, `Thread/PoolUnbridgeNode.lean`);
* at each predicate, `nb` too, in a model with a part that has the whole cell of a lock, not
  held, for a precise formula: `acquire ℓ; release ℓ; ret x` is equal as a pool to `ret x`
  (`Pool.EquivS.acquire_release`), and the generator of `acquire` has no predicate
  (`Pool.EquivS.not_piSafe_acquire`).

* `not_keepsEffAt_pool`: (T4) (b) fails of the equality of pools at `ro` and at `det`, by
  `newlock-destroy`.
* `not_keepsEffAt_pool_acquire`: it fails at each predicate, by `acquire-release₁`.
* `not_keepsEff_pool`: so (T4) (b) fails of it.

So the soundness of `eq-effect` for the equality of pools is not to come from (T4) (b) of that
equality: an equation without a law of threads holds of `≈_T`, which keeps the predicates, and
`≈_T` is within the equality of pools ((P7)).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- A tree that is equal as a pool to `ret x`, at a part with which it is safe, and that is not
`π`-safe: (T4) (b) fails of the equality of pools at `π`. -/
theorem not_keepsEffAt_pool_of (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSemD16 I) {π : Pred}
    {X : Type} [Nominal 𝔸 X] {x : X} {c : T.Tr X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X))
    (hs0 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (heq : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.ret x : T.Tr X) p →
      Pool.EquivSRev I.Mt T.sem (fun _ => ∅) D c (Tree.ret x) p)
    (hnot : ¬ I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π) (Machine.namesPost Set.univ) (fun _ => ∅) D
      c p) :
    ¬ (EqSemD16.pool T hE hI hW1 hL).KeepsEffAt Es π :=
  proof_not_keepsEffAt_pool_of hE hI hW1 hL Es hp hx hs0 heq hnot

/-- **(T4) (b) fails of the equality of pools at `ro` and at `det`**, where a precise formula `R`
has a part `pR`, within some part `p`: by `newlock-destroy`. -/
theorem not_keepsEffAt_pool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSemD16 I) {π : Pred}
    (hπ : π ≠ .nb) {X : Type} [Nominal 𝔸 X] (x : X) {R : T.Fml} (hP : Precise T.sem R)
    {pR p₀ p : Part 𝔸 W T.Fml} (hm : pR ∈ T.sem R) (hj : Join pR p₀ p) :
    ¬ (EqSemD16.pool T hE hI hW1 hL).KeepsEffAt Es π :=
  proof_not_keepsEffAt_pool hE hI hW1 hL Es hπ x hP hm hj

/-- **(T4) (b) fails of the equality of pools at each predicate**, where a part `p` has the whole
cell of a lock `ℓ`, not held, for a precise formula: by `acquire-release₁`. -/
theorem not_keepsEffAt_pool_acquire (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSemD16 I) (π : Pred)
    {X : Type} [Nominal 𝔸 X] (x : X) {R : T.Fml} (hP : Precise T.sem R) {ℓ : 𝔸}
    {p₀ p : Part 𝔸 W T.Fml} (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p) :
    ¬ (EqSemD16.pool T hE hI hW1 hL).KeepsEffAt Es π :=
  proof_not_keepsEffAt_pool_acquire hE hI hW1 hL Es π x hP hfull

/-- **(T4) (b) fails of the equality of pools**, where a precise formula has a part. -/
theorem not_keepsEff_pool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSemD16 I) {R : T.Fml}
    (hP : Precise T.sem R) {pR p₀ p : Part 𝔸 W T.Fml} (hm : pR ∈ T.sem R) (hj : Join pR p₀ p) :
    ¬ (EqSemD16.pool T hE hI hW1 hL).KeepsEff Es := fun hK =>
  not_keepsEffAt_pool hE hI hW1 hL Es (π := .det) (fun e => nomatch e) PUnit.unit hP hm hj
    (hK .det)

end Ref

end SSA
