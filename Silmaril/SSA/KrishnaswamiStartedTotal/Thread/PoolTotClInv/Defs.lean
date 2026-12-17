module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotBelow.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClInv.Thms

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Thread/PoolTotClInv.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

@[expose] public section

universe u

namespace SSA.V5f8fd950.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (ThrPost)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- One live thread at rank `α`. The known names cover its reservation, the lockset covers its
held cells, and the return and stop posts respect its run token. -/
def ClAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ) (D : Finset 𝔸)
    (o : Option Fml) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (α : Ordinal.{u}) :
    Prop :=
  ∃ (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml) (D₀ : Finset 𝔸) (m : WithTop ℕ) (O : Finset ℕ),
    D₀ ⊆ D ∧ TotClO M sem lvl α Q Sp D₀ c p m O ∧ HeldInv lvl p O ∧ ThrPost sem lvl o Q Sp m

/-- The closed-pool invariant. Active threads have ranks and matching tokens. Other slots of the
pool contain no held locks. -/
structure GoodCl (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ)
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (Rk : 𝔸 → Ordinal.{u}) : Prop where
  thr : ∀ t c p, σ.pool.val t = some (c, p) → ClAt M sem lvl D (σ.tok.val t) c p (Rk t)
  run : ∀ a Q, σ.th.val a = some (Q, .running) → a ∈ σ.pool.dom ∧ σ.tok.val a = some Q
  free : ∀ ℓ R r, σ.lk.val ℓ = some (R, .free r) → NoHeld r
  stopped : ∀ a Q r, σ.th.val a = some (Q, .stopped r) → NoHeld r
  out : ∀ t x r, σ.out.val t = some (x, r) → NoHeld r
  rest : NoHeld σ.rest

end SSA.V5f8fd950.SC.Pool
