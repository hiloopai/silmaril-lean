module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Ends.Thms
import Silmaril.Proofs.SSA.RunInvariance.Segment

/-!
# First-segment exits on SC pool runs

New proofs for Neel Krishnaswami's `ssa-v2` model, `invariant-safety.md` §4 (K3).
See [the guide](../../../../docs/ssa/ssa-v2/run-invariance.md).
-/

public section

universe u

namespace SSA.RunInvariance

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml X : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Pool.Env 𝔸 W Fml X}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {Q : Finset 𝔸 → Set (X × W)}

/-- Every outbox entry on a run from one thread with only exits comes from a first-segment
exit of that very thread. The segment may know fewer names than the pool. -/
theorem reach_out_segEnd {t s : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    {D₁ D' : Finset 𝔸} {q q' : E.Q} {σ : Cfg 𝔸 S W Fml X} {x : X} {r : Part 𝔸 W Fml}
    (he : M.EndsIn Q D c p.1) (hD : D ⊆ D₁)
    (hr : (Pool.sys M sem E).Reach (D₁, Cfg.one T t c p o, q) (D', σ, q'))
    (ho : σ.out.val s = some (x, r)) :
    s = t ∧ r.2 = p.2 ∧ ∃ K, D ⊆ K ∧ K ⊆ D' ∧
      M.SegEnd D (Tree.cut c) p.1 K (Sum.inl x) r.1 ∧ (x, r.1) ∈ Q K :=
  Proofs.reach_out_segEnd he hD hr ho

/-- Strengthen an arbitrary run triple by the actual segment exit, its specification at
the segment's names, and preservation of tokens. Neither post needs to be monotone. -/
theorem validRuns_segment {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hv : ValidRuns M sem Post Sp D c p)
    (he : M.EndsIn Q D c p.1) :
    ValidRuns M sem (Machine.endsPost Post (fun D' => {y | ∃ K, D ⊆ K ∧ K ⊆ D' ∧
      M.SegEnd D (Tree.cut c) p.1 K (Sum.inl y.1) y.2 ∧ y ∈ Q K}) p.2) Sp D c p :=
  Proofs.validRuns_segment hv he

/-- Run analogue of `Machine.SafeD.of_ends`. Only the *added* return predicate
must persist when the pool learns names beyond those learned by the segment. -/
theorem validRuns_of_ends {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hv : ValidRuns M sem Post Sp D c p)
    (he : M.EndsIn Q D c p.1) (hQ : Monotone Q) :
    ValidRuns M sem (Machine.endsPost Post Q p.2) Sp D c p :=
  Proofs.validRuns_of_ends hv he hQ

end SSA.RunInvariance
