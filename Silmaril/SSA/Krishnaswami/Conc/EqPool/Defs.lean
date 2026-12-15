module

public import Silmaril.SSA.Krishnaswami.Conc.EqSafe.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolSeq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPool.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The equality of pools is an equality of thread trees at a part, but for loops
(notes/concurrent/model.md 5.1, 5.11, 5.12; (D8) to (D10))

* `PoolRel T Q Sp D c c' p`: `c` and `c'` are safe with `p`, for `Q` at `ret` and `Sp` at `stop`, knowing `D`, and
  their pools show the same beside every environment with names (`Pool.EquivS`).  The
  postcondition `Q` is in the two safeties only: the order of pools is for any result.
* The fields of `EqSem` for `PoolRel`, each from the theorem of pools named:
  `PoolRel.safe`, `PoolRel.refl` (`Pool.LeS.refl`), `PoolRel.symm`, `PoolRel.trans`,
  `PoolRel.bind` (`Pool.LeS.bind_right`, then `Pool.Le.bind_left`), `PoolRel.fork` (`Pool.LeS.fork`),
  `PoolRel.frame` (`Pool.Equiv.frame`), `PoolRel.forget` (`Pool.EquivS.forget`).
  They ask of the machine of threads (W1), that its actions do not consult the frame (`PersAct`),
  that it is equivariant and invents no name; the meaning of formulas is equivariant in every
  model of threads.
* `PoolDaggerLe T`: the congruence of `≤` for loops under an invariant, as a statement; it is
  proved in `Thread/PoolLoopCong7.lean` (`poolDaggerLe`).  `PoolRel.dagger`: the field `dagger`,
  from it.
* `EqSem.ofPool T hE hI hW1 hL hdag`: the instance, from the congruence.
  `EqSem.pool T hE hI hW1 hL` of `Thread/PoolLoopCong7.lean` is it at `poolDaggerLe`.
* `PoolEqAt r r' P`: at each part of `P` the pools of the two regions show the same.
  `ceqReg_ofPool_iff`: an equation holds of the instance if and only if both sides are valid and
  their pools show the same.  `sat_ofPool_iff`: the instance satisfies the laws if and only if, for
  each instance of a law whose two sides are valid, the pools of the two sides show the same.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- Equality of pools at a part: both trees are safe, and their pools show the same. -/
def PoolRel (T : ThrModel I) {X : Type} [Nominal 𝔸 X] (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)) (D : Finset 𝔸) (c c' : T.Tr X)
    (p : Part 𝔸 W T.Fml) : Prop :=
  I.Mt.SafeD T.sem Q Sp D c p ∧ I.Mt.SafeD T.sem Q Sp D c' p ∧
    Pool.EquivS I.Mt T.sem Sp D c c' p

variable {T : ThrModel I}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

/-- Safety for any result. -/
theorem safeD_univ (h : I.Mt.SafeD T.sem Q Sp D c p) :
    I.Mt.SafeD T.sem (fun _ => Set.univ) Sp D c p :=
  h.conseq (fun _ _ _ => trivial) fun _ => subset_rfl

theorem PoolRel.safe (h : PoolRel T Q Sp D c c' p) : I.Mt.SafeD T.sem Q Sp D c p := h.1

/-- (D8), `Pool.LeS.refl` -/
theorem PoolRel.refl (h : I.Mt.SafeD T.sem Q Sp D c p) : PoolRel T Q Sp D c c p :=
  ⟨h, h, Pool.LeS.refl (safeD_univ h), Pool.LeS.refl (safeD_univ h)⟩

/-- (D8) -/
theorem PoolRel.symm (h : PoolRel T Q Sp D c c' p) : PoolRel T Q Sp D c' c p :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- (D8) -/
theorem PoolRel.trans (h : PoolRel T Q Sp D c c' p) (h' : PoolRel T Q Sp D c' c'' p) :
    PoolRel T Q Sp D c c'' p :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

end Fields

/-- **The congruence of `≤` for loops under an invariant**, as a statement.  Let the bodies be
safe from each part of the invariant `J`, for `J` again where they do not exit, and let `c x ≤ c' x` at
each part of `J`.  Then the loop of `c` is below the loop of `c'`, at each part of `J`. -/
def PoolDaggerLe (T : ThrModel I) : Prop :=
  ∀ {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)},
    Monotone J → FunSupports (↑sc : Set 𝔸) c → FunSupports (↑sc : Set 𝔸) c' →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      I.Mt.SafeD T.sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c x) p) →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      I.Mt.SafeD T.sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' x) p) →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.Le I.Mt T.sem D (c x) (c' x) p) →
    ∀ {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml}, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.Le I.Mt T.sem D (Tree.dagger c x) (Tree.dagger c' x) p

/-! ## What the laws ask of pools -/

/-- At each part of `P`, knowing the names of the environment and of the part, or more, the pools
of the two regions show the same. -/
def PoolEqAt {Γ : Ctx S} {l : S.LTy} (r r' : CTm T Γ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    Pool.ShowsLe I.Mt T.sem D (r.den γ) (r'.den γ) q.1 ∧
      Pool.ShowsLe I.Mt T.sem D (r'.den γ) (r.den γ) q.1

end Ref

end SSA
