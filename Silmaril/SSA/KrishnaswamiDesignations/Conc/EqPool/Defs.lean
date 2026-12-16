module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolSeq.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPool.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- Equality of pools at a part: both trees are safe, and their pools show the same. -/
def _root_.SSA.Designated.SC.PoolRel (T : ThrModel I.toInterpretation 𝒩) {X : Type} [Nominal 𝔸 X]
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)) (D : Finset 𝔸) (c c' : T.Tr X)
    (p : Part 𝔸 W T.Fml) : Prop :=
  I.Mt.SafeDRev T.sem Q Sp D c p ∧ I.Mt.SafeDRev T.sem Q Sp D c' p ∧
    Pool.EquivSRev I.Mt T.sem Sp D c c' p

variable {T : ThrModel I.toInterpretation 𝒩}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

/-- Safety for any result. -/
theorem safeD_univ (h : I.Mt.SafeDRev T.sem Q Sp D c p) :
    I.Mt.SafeDRev T.sem (fun _ => Set.univ) Sp D c p :=
  h.conseq (fun _ _ _ => trivial) fun _ => subset_rfl

theorem _root_.SSA.Designated.SC.PoolRel.safe (h : PoolRel T Q Sp D c c' p) : I.Mt.SafeDRev T.sem Q Sp D c p :=
    h.1

/-- (D8), `Pool.LeS.refl` -/
theorem _root_.SSA.Designated.SC.PoolRel.refl (h : I.Mt.SafeDRev T.sem Q Sp D c p) : PoolRel T Q Sp D c c p :=
  ⟨h, h, Pool.LeSRev.refl (safeD_univ h), Pool.LeSRev.refl (safeD_univ h)⟩

/-- (D8) -/
theorem _root_.SSA.Designated.SC.PoolRel.symm (h : PoolRel T Q Sp D c c' p) : PoolRel T Q Sp D c' c p :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- (D8) -/
theorem _root_.SSA.Designated.SC.PoolRel.trans (h : PoolRel T Q Sp D c c' p) (h' : PoolRel T Q Sp D c' c'' p) :
    PoolRel T Q Sp D c c'' p :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

end Fields

/-- **The congruence of `≤` for loops under an invariant**, as a statement.  Let the bodies be
safe from each part of the invariant `J`, for `J` again where they do not exit, and let `c x ≤ c' x` at
each part of `J`.  Then the loop of `c` is below the loop of `c'`, at each part of `J`. -/
def PoolDaggerLe (T : ThrModel I.toInterpretation 𝒩) : Prop :=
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

/-! ## What the laws ask of pools -/

/-- At each part of `P`, knowing the names of the environment and of the part, or more, the pools
of the two regions show the same. -/
def _root_.SSA.Designated.SC.PoolEqAt {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r r' : CTm T Γ ξ l .reg)
    (P : CAssn T Γ) :
    Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    Pool.ShowsLe I.Mt T.sem D (r.den γ) (r'.den γ) q.1 ∧
      Pool.ShowsLe I.Mt T.sem D (r'.den γ) (r.den γ) q.1

end Ref

end SSA.Designated
