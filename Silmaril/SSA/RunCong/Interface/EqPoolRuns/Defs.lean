module

public import Silmaril.SSA.RunCong.Interface.EqSemRuns.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRuns.lean
   Revision 19b93989c0e5fa834f9d6f55e99d1fc3b8feda3f.
   See docs/ssa/ssa-v2/comparisons/run-cong-interface.md. -/

@[expose] public section
namespace SSA.Designated.SC
open Nom SepAlg SSA.Designated.Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- Equality of pools at a part, on runs, for trees valid on runs: both trees are valid on runs,
and they are equal on runs. -/
def _root_.SSA.SC.PoolRelRuns (T : ThrModel I.toInterpretation 𝒩) {X : Type} [Nominal 𝔸 X]
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)) (D : Finset 𝔸) (c c' : T.Tr X)
    (p : Part 𝔸 W T.Fml) : Prop :=
  Pool.ValidRuns I.Mt T.sem Q Sp D c p ∧ Pool.ValidRuns I.Mt T.sem Q Sp D c' p ∧
    Pool.EquivR I.Mt T.sem Sp D c c' p

/-- **The two infinite clauses of the congruence for loops, on runs, as a statement.**  Let the
bodies be valid on runs from each part of the invariant `J`, for `J` again where they do not exit,
and let `c x ≤ c' x` on runs at each part of `J`.  Then the pool of `c'† x` has the divergences and
the infinite traces of the pool of `c† x`, at each part of `J`. -/
def _root_.SSA.Ref.PoolDaggerInf (T : ThrModel I.toInterpretation 𝒩) : Prop :=
  ∀ {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)},
    Monotone J → FunSupports (↑sc : Set 𝔸) c → FunSupports (↑sc : Set 𝔸) c' →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.ValidRuns I.Mt T.sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c x) p) →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.ValidRuns I.Mt T.sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' x) p) →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.LeRet I.Mt T.sem D (c x) (c' x) p) →
    ∀ {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml}, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.ShowsInfS I.Mt T.sem (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p

export _root_.SSA.SC (PoolRelRuns)
export _root_.SSA.Ref (PoolDaggerInf)

end SSA.Designated.SC

namespace SSA.SC
export _root_.SSA.Ref (PoolDaggerInf)
end SSA.SC
