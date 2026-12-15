module

public import Silmaril.SSA.Krishnaswami.Thread.Safe.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Held.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Measure.Thms
public import Silmaril.SSA.Krishnaswami.Par.SafeTotal.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Run.Thms
public import Silmaril.SSA.Krishnaswami.Thread.BigJoin.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Comm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/World.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The world, and the theorem (lab-assertions-threads.md §4, §9)

The world is over a family of relations of safety (`Stages` of `Thread/Safe.lean`): the greatest
relation, or the stages of the least one.

* `GoodAt`, `GoodPool 𝒬 μ D σ k`: the state `σ` of the scheduler is good at the part `k` of the state of the
  model.  Each thread has a part, and each lock has one; their product is `k` with some tokens; the
  tokens agree with `σ`; each thread is safe with its part, at a member of the family, at its level and
  with its lockset.  `μ` is the measure: the multiset of those members.  In the total mode the lockset
  of a thread has the levels of the cells that it holds, and the part of a lock has no held cell.
* `GoodAt.step_safe`: the step of an enabled thread of a good state is safe, and leads to a good
  state, whose measure is below (`turnPost`).
* `GoodPool.body_safe`, `GoodPool.run_safe`: so `run σ` is safe with `k`, in the machine with the actions of
  a scheduler, in the sense of `Par/Safe.lean`.
* `run_triple`, `run_triple_safeT`: if the main thread `c` is safe with each `(h, ∅)` for `h ∈ P`, then
  `run (init c) : P ⟶ 𝒬⁺`.

The total mode is in `Thread/Total.lean`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-! ## Regrouping -/

section Alg

variable {L : Type*} [SepAlg L]

/-- `(a · b) · c = (a · c) · b` -/
theorem join_xchg {a b c ab z : L} (h1 : Join a b ab) (h2 : Join ab c z) :
    ∃ ac, Join a c ac ∧ Join ac b z := by
  obtain ⟨bc, hbc, h3⟩ := join_assoc h1 h2
  obtain ⟨ac, hac, h4⟩ := join_assoc' h3 (join_comm hbc)
  exact ⟨ac, hac, h4⟩

end Alg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-! ## The world -/

variable {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

/-- The postcondition of a thread at `ret`: `𝒬` for the main thread, and none for a child. -/
def postQ (tot : Prop) (𝒬 : Set (X × Part 𝔸 W Fml)) : Thr 𝔸 → PostT 𝔸 W Fml X
  | .inl _ => fun _ _ => ∅
  | .inr _ => retPost tot 𝒬

/-- The postcondition of a thread at `stop`: the formula of its handle for a child, and none for
the main thread. -/
def postS (tot : Prop) (sem : Fml → Set (Part 𝔸 W Fml)) (Qa : 𝔸 → Fml) : Thr 𝔸 → PostP 𝔸 W Fml
  | .inl a => stopPost tot sem (Qa a)
  | .inr _ => fun _ _ => ∅

/-- The level of a thread: that of the formula of its handle for a child; the main thread is above
every level. -/
def thrLvl (lvl : Fml → ℕ) (Qa : 𝔸 → Fml) : Thr 𝔸 → WithTop ℕ
  | .inl a => (lvl (Qa a) : WithTop ℕ)
  | .inr _ => ⊤

namespace Machine

variable (tot : Prop) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ)
  {ρ : Type*} (Sf : ρ → SafeRel 𝔸 S W Fml X) (lt : ρ → ρ → Prop)

/-- `σ` is good at `k`, with this registry (`Qa`, `Rl`), these parts of the threads (`P`) and of the
locks (`Rp`), these tokens, these members of the family of safety (`Rk`), and these locksets (`Ob`). -/
structure GoodAt (𝒬 : Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (σ : St 𝔸 S X) (k : W)
    (Qa Rl : 𝔸 → Fml) (P : Thr 𝔸 → Part 𝔸 W Fml) (Rp : 𝔸 → Part 𝔸 W Fml)
    (xT xL : Part 𝔸 W Fml) (τ : Tok 𝔸 Fml) (Rk : Thr 𝔸 → ρ) (Ob : Thr 𝔸 → Finset ℕ) : Prop where
  /-- the product of the parts of the threads -/
  threads : BigJoin P σ.threads xT
  /-- the product of the parts of the locks -/
  locks : BigJoin Rp σ.lk.dom xL
  /-- the whole -/
  whole : Join xT xL (k, τ)
  /-- the handles are those of the joinable children -/
  hdls : ∀ a, τ.1.val a = if σ.mode a = some ThrMode.joinable then some ⟨Qa a⟩ else none
  /-- the cells are whole, and held exactly if the lock is -/
  cells : ∀ ℓ, τ.2.1.val ℓ =
    (σ.lk.val ℓ).map fun s => LCell.full (decide (s = LockSt.held)) (Rl ℓ)
  /-- each thread is safe with its part, at its level and with its lockset -/
  safe : ∀ i t, σ.tree i = some t →
    Sf (Rk i) (postQ tot 𝒬 i) (postS tot sem Qa i) D t (P i) (thrLvl lvl Qa i) (Ob i)
  /-- the formula of a detached child has only the empty part -/
  det : ∀ a, σ.mode a = some ThrMode.detached → ∀ pq ∈ sem (Qa a), pq = emp
  /-- the part of a free lock is in its formula -/
  free : ∀ ℓ, σ.lk.val ℓ = some LockSt.free → Rp ℓ ∈ sem (Rl ℓ)
  /-- a held lock has no part -/
  held : ∀ ℓ, σ.lk.val ℓ = some LockSt.held → Rp ℓ = emp
  /-- in the total mode, the lockset of a thread has the levels of the cells that it holds -/
  heldInv : tot → ∀ i, i ∈ σ.threads → HeldInv lvl (P i) (Ob i)
  /-- in the total mode, the part of a lock has no held cell -/
  lockNoHeld : tot → ∀ ℓ, NoHeld (Rp ℓ)
  thrD : σ.thr.dom ⊆ D
  lkD : σ.lk.dom ⊆ D
  kD : supp k ⊆ D
  tokD : supp τ ⊆ D

/-- `σ` is good at `k`, for the postcondition `𝒬` of the main thread, knowing `D`; `μ` is the measure:
the members of the family at which the threads are safe. -/
def GoodPool (𝒬 : Set (X × Part 𝔸 W Fml)) (μ : Multiset ρ) (D : Finset 𝔸) (σ : St 𝔸 S X) (k : W) :
    Prop :=
  ∃ Qa Rl P Rp xT xL τ Rk Ob, GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob ∧
    σ.threads.val.map Rk = μ

variable {M : Machine 𝔸 S W} {tot sem lvl Sf lt} {𝒬 : Set (X × Part 𝔸 W Fml)} {D D' : Finset 𝔸} {σ : St 𝔸 S X}
  {k : W} {Qa Rl : 𝔸 → Fml} {P : Thr 𝔸 → Part 𝔸 W Fml} {Rp : 𝔸 → Part 𝔸 W Fml}
  {xT xL : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} {Rk : Thr 𝔸 → ρ} {Ob : Thr 𝔸 → Finset ℕ} {μ : Multiset ρ}

/-! ## One turn -/

/-- The postcondition of `run`: the main thread has its postcondition, with a part of the state. -/
def plus (𝒬 : Set (X × Part 𝔸 W Fml)) : Set (X × W) :=
  {y | ∃ h τ, (y.1, ((h, τ) : Part 𝔸 W Fml)) ∈ 𝒬 ∧ Sub h y.2}

variable (tot sem lvl Sf lt) in
/-- The postcondition of one turn of the loop, from a state with the measure `μ`: `plus 𝒬` at an exit,
and if not a good state with a measure that is below. -/
def turnPost (𝒬 : Set (X × Part 𝔸 W Fml)) (μ : Multiset ρ) :
    Finset 𝔸 → Set ((X ⊕ St 𝔸 S X) × W) :=
  fun D => sumPost (plus 𝒬) {y | ∃ μ', Relation.TransGen (Relation.CutExpand lt) μ' μ ∧
    GoodPool tot sem lvl Sf 𝒬 μ' D y.1 y.2}

end Machine

end SSA
