module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawR.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStageOps.Thread.PoolLawR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawR.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

omit [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A thread that waits is at a `join`, at an `acquire` or at an action of the model. -/
theorem Waits.kind {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {z : Part 𝔸 W Fml}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    (h : Waits M D σ z (Tree.node a κ)) :
    a.kind = .inr .join ∨ a.kind = .inr .acquire ∨ ∃ k, a.kind = .inl k :=
  Waits.proof_kind h

omit [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A thread that waits is at a node. -/
theorem Waits.node {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {z : Part 𝔸 W Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (h : Waits M D σ z c) :
    ∃ (α : (thrSigF 𝔸 Fml S).Act) (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X),
      c = Tree.node α κ :=
  Waits.proof_node h

omit [Infinite 𝔸] in
/-- A tree whose renaming is a node is a node of the same kind. -/
theorem node_of_smul_node {π : FinPerm 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    (h : π • c = Tree.node a κ) :
    ∃ (a' : (thrSigF 𝔸 Fml S).Act)
      (κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R X),
      c = Tree.node a' κ' ∧ a'.kind = a.kind := by
  have e : c = π⁻¹ • Tree.node a κ := by rw [← h, inv_smul_smul]
  rw [Tree.smul_node] at e
  exact ⟨_, _, e, rfl⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A thread at a `join` of a thread that has not stopped has no step. -/
theorem Step.not_join {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hr : ∀ Q pq, σ.th.val a ≠ some (Q, .stopped pq)) : False :=
  Step.proof_not_join h hs hr

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A thread at an `acquire` of a lock that is not free has no step. -/
theorem Step.not_acquire {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p))
    (hr : ∀ R r, σ.lk.val ℓ ≠ some (R, .free r)) : False :=
  Step.proof_not_acquire h hs hr

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A thread at a node at which a thread of another pool waits has no step**, if the wholes of
the two pools have the same first component, a thread that has stopped in the first is not
running in the other, and a lock that the other holds is held in the first. -/
theorem Step.not_of_waits {D : Finset 𝔸} {σ τ σ₁ : Cfg 𝔸 S W Fml X} {g z z' : Part 𝔸 W Fml}
    {s : 𝔸} {B N : Finset 𝔸} {α : (thrSigF 𝔸 Fml S).Act}
    {κ κ' : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hw : Waits M D τ z' (Tree.node α κ')) (hF : FitsAt sem σ g z) (hz : z.1 = z'.1)
    (hth : ∀ b Q pq, σ.th.val b = some (Q, .stopped pq) → ∀ Q', τ.th.val b ≠ some (Q', .running))
    (hlk : ∀ ℓ R, τ.lk.val ℓ = some (R, .held) → σ.lk.val ℓ = some (R, .held))
    (hs : σ.pool.val s = some (Tree.node α κ, p)) (h : Step M sem σ g s B N σ₁)
    (hd : Disjoint B D) : False :=
  Step.proof_not_of_waits hw hF hz hth hlk hs h hd

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread that is running has not stopped. -/
theorem not_stopped_of_running {T : Tbl 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (h : T.th.val a = some (Q, .running)) : ∀ Q' pq, T.th.val a ≠ some (Q', .stopped pq) :=
  fun _ _ h' => by cases (Prod.mk.inj (Option.some.inj (h'.symm.trans h))).2

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A lock that is held is not free. -/
theorem not_free_of_held {T : Tbl 𝔸 W Fml} {ℓ : 𝔸} {R : Fml}
    (h : T.lk.val ℓ = some (R, .held)) : ∀ R' r, T.lk.val ℓ ≠ some (R', .free r) :=
  fun _ _ h' => by cases (Prod.mk.inj (Option.some.inj (h'.symm.trans h))).2

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The pool of one thread at a `join` of a thread that has not stopped, beside which the
environment has no move, is dead. -/
theorem dead_one_join {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    (hr : ∀ Q pq, T.th.val a ≠ some (Q, .stopped pq))
    (hm : ∀ acc u', ¬ (sys M sem E).move
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .join, a⟩ κ, p), tk, out, rest⟩, q) acc u') :
    (sys M sem E).Dead
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .join, a⟩ κ, p), tk, out, rest⟩, q) :=
  proof_dead_one_join hr hm

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The pool of one thread at an `acquire` of a lock that is not free, beside which the environment
has no move, is dead. -/
theorem dead_one_acquire {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml}
    {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    (hr : ∀ R r, T.lk.val ℓ ≠ some (R, .free r))
    (hm : ∀ acc u', ¬ (sys M sem E).move
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p), tk, out, rest⟩, q) acc u') :
    (sys M sem E).Dead
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p), tk, out, rest⟩, q) :=
  proof_dead_one_acquire hr hm

/-! ## A relation with an index -/

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **The fifth clause from a relation with an index, up to a renaming.**  As `stuck_of_isim`, for
a relation in which the state of the environment of the second is that of the first renamed,
by a renaming that fixes the names known at the start. -/
theorem stuck_of_isim_ren (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {R : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).ISim (sys M sem E) R) {D : Finset 𝔸}
    (hq : ∀ n u v, R n u v → ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ v.2.2 = π • u.2.2)
    (hdead : ∀ n u v, R n u v → Sound M sem E u → Sound M sem E v →
      Known E u.1 u.2.1 u.2.2 → Known E v.1 v.2.1 v.2.2 → u.2.1.pool.dom ≠ ∅ →
      (sys M sem E).Dead u →
      ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v')
    {n : ℕ} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hR : R n (D, σ, q) (D, σ', q))
    (hK : Known E D σ q) (hK' : Known E D σ' q) (hG : Sound M sem E (D, σ, q))
    (hG' : Sound M sem E (D, σ', q)) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q' :=
  proof_stuck_of_isim_ren hW hE hsem h hq hdead hR hK hK' hG hG'

/-- **A pool that comes by steps to a pool that is stuck where another is, knowing more, is stuck
where that one is.**  The pool `σ'` comes by steps to `σ₂`, knowing `D₂` then, and `σ₂` is stuck where `σ` is
when both know `D₂`.  A run of `σ` knowing `D` to a dead state is, renamed, a run of `σ` knowing `D₂` to a
dead state. -/
theorem stuck_of_sreach_le (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₂ : Finset 𝔸} {σ σ' σ₂ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (hK' : Known E D σ' q) (hD : D ⊆ D₂)
    (hr : (sys M sem E).SReach (D, σ', q) (D₂, σ₂, q))
    (hle : ∀ q', StuckAt M sem E D₂ σ q q' → StuckAt M sem E D₂ σ₂ q q') :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q' :=
  proof_stuck_of_sreach_le hW hE hsem hK hK' hD hr hle

end Pool

end SSA
