module

import Silmaril.SSA.KrishnaswamiStageInvariant.Thms
import Silmaril.SSA.KrishnaswamiForwardGuard.Thread.PoolLazyS4.Thms

/-! Use the stage and token clauses of Neel Krishnaswami's S4 invariant.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Vcf4d4394.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Ve2a996fe.SC.Pool (LzSt tkn Env.lazyOf)
open _root_.SSA.V0ec8184a.SC.Pool (FwdRunOk)
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W Fml Y A A' : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

/-- A token at a private thread copy already violates (I4) on the
empty chain. No condition about a lock being free is needed here. -/
theorem tokenRefutes {X Q : Type u} {σ : Cfg 𝔸 S W Fml X}
    {g g₀ : Part 𝔸 W Fml} {x : LzSt 𝔸 S W Fml Y Q} {a : 𝔸}
    (prod : BigJoin (σ.part g) (σ.slots.filter fun i => slotOwn i) g₀)
    (copy : a ∈ x.pool.th.dom \ x.priv) (has : a ∈ tkn g₀) :
    ¬ NoExp sem σ g x :=
  fun inv => (inv g₀ g₀ σ prod .nil).2 a copy has

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

/-- Preservation is the extra premise of the run implication. -/
theorem runFromKeep {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Y ⊕ A' → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (keep : S4KeepOk M sem E fz own G Rs F Jr J J' sd c c' τ) :
    FwdRunOk M sem E fz own G Rs F Jr J J' sd c c' τ := by
  fail_if_success exact SSA.V77bedd6d.SC.Pool.givenChainOk
  fail_if_success
    have _ : SSA.V77bedd6d.SC.Pool.FwdRunOk M sem E fz own G Rs F Jr J J' sd c c' τ :=
      fwdRunOk_of keep
  exact fwdRunOk_of keep

end SSA.Vcf4d4394.SC.Pool.Clients
