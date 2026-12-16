module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPool.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- Equality of pools at a part: both trees are safe, and their pools show the same. -/
def PoolRelD16 (T : ThrModelD16 I) {X : Type} [Nominal 𝔸 X] (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)) (D : Finset 𝔸) (c c' : T.Tr X)
    (p : Part 𝔸 W T.Fml) : Prop :=
  I.Mt.SafeDRev T.sem Q Sp D c p ∧ I.Mt.SafeDRev T.sem Q Sp D c' p ∧
    Pool.EquivSRev I.Mt T.sem Sp D c c' p

variable {T : ThrModelD16 I}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

/-- Safety for any result. -/
theorem safeD_univD16 (h : I.Mt.SafeDRev T.sem Q Sp D c p) :
    I.Mt.SafeDRev T.sem (fun _ => Set.univ) Sp D c p :=
  h.conseq (fun _ _ _ => trivial) fun _ => subset_rfl

theorem PoolRelD16.safe (h : PoolRelD16 T Q Sp D c c' p) : I.Mt.SafeDRev T.sem Q Sp D c p := h.1

/-- (D8), `Pool.LeS.refl` -/
theorem PoolRelD16.refl (h : I.Mt.SafeDRev T.sem Q Sp D c p) : PoolRelD16 T Q Sp D c c p :=
  ⟨h, h, Pool.LeSRev.refl (safeD_univD16 h), Pool.LeSRev.refl (safeD_univD16 h)⟩

/-- (D8) -/
theorem PoolRelD16.symm (h : PoolRelD16 T Q Sp D c c' p) : PoolRelD16 T Q Sp D c' c p :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- (D8) -/
theorem PoolRelD16.trans (h : PoolRelD16 T Q Sp D c c' p) (h' : PoolRelD16 T Q Sp D c' c'' p) :
    PoolRelD16 T Q Sp D c c'' p :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

end Fields

/-- **The congruence of `≤` for loops under an invariant**, as a statement.  Let the bodies be
safe from each part of the invariant `J`, for `J` again where they do not exit, and let `c x ≤ c' x` at
each part of `J`.  Then the loop of `c` is below the loop of `c'`, at each part of `J`. -/
def PoolDaggerLeD16 (T : ThrModelD16 I) : Prop :=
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
def PoolEqAtD16 {Γ : Ctx S} {l : S.LTy} (r r' : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    Pool.ShowsLe I.Mt T.sem D (r.den γ) (r'.den γ) q.1 ∧
      Pool.ShowsLe I.Mt T.sem D (r'.den γ) (r.den γ) q.1

end Ref

end SSA
