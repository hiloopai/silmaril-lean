module

public import Silmaril.SSA.Krishnaswami.Conc.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPool.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- Equality of pools at a part: both trees are safe, and their pools show the same. -/
def PoolRelRev (T : ThrModel I) {X : Type} [Nominal 𝔸 X] (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)) (D : Finset 𝔸) (c c' : T.Tr X)
    (p : Part 𝔸 W T.Fml) : Prop :=
  I.Mt.SafeDRev T.sem Q Sp D c p ∧ I.Mt.SafeDRev T.sem Q Sp D c' p ∧
    Pool.EquivSRev I.Mt T.sem Sp D c c' p

variable {T : ThrModel I}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

/-- Safety for any result. -/
theorem safeD_univRev (h : I.Mt.SafeDRev T.sem Q Sp D c p) :
    I.Mt.SafeDRev T.sem (fun _ => Set.univ) Sp D c p :=
  h.conseq (fun _ _ _ => trivial) fun _ => subset_rfl

theorem PoolRelRev.safe (h : PoolRelRev T Q Sp D c c' p) : I.Mt.SafeDRev T.sem Q Sp D c p := h.1

/-- (D8), `Pool.LeS.refl` -/
theorem PoolRelRev.refl (h : I.Mt.SafeDRev T.sem Q Sp D c p) : PoolRelRev T Q Sp D c c p :=
  ⟨h, h, Pool.LeSRev.refl (safeD_univRev h), Pool.LeSRev.refl (safeD_univRev h)⟩

/-- (D8) -/
theorem PoolRelRev.symm (h : PoolRelRev T Q Sp D c c' p) : PoolRelRev T Q Sp D c' c p :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- (D8) -/
theorem PoolRelRev.trans (h : PoolRelRev T Q Sp D c c' p) (h' : PoolRelRev T Q Sp D c' c'' p) :
    PoolRelRev T Q Sp D c c'' p :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

end Fields

/-- **The congruence of `≤` for loops under an invariant**, as a statement.  Let the bodies be
safe from each part of the invariant `J`, for `J` again where they do not exit, and let `c x ≤ c' x` at
each part of `J`.  Then the loop of `c` is below the loop of `c'`, at each part of `J`. -/
def PoolDaggerLeRev (T : ThrModel I) : Prop :=
  ∀ {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)},
    Monotone J → FunSupports (↑sc : Set 𝔸) c → FunSupports (↑sc : Set 𝔸) c' →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      I.Mt.SafeDRev T.sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c x) p) →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      I.Mt.SafeDRev T.sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' x) p) →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.LeRev I.Mt T.sem D (c x) (c' x) p) →
    ∀ {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml}, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.LeRev I.Mt T.sem D (Tree.dagger c x) (Tree.dagger c' x) p

end Ref

end SSA
