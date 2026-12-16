module

public import Silmaril.SSA.MixedSCBounds.Projection.Defs
import Silmaril.Proofs.SSA.MixedSCBounds.Projection

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {N : Machine 𝔸 (S.withView 𝔸) (Mem 𝔸)} {M : Machine 𝔸 S W} {ρ : Mem 𝔸 → W}
  {c d : St 𝔸 S X × Views 𝔸} {m n : Mem 𝔸} {B : Finset 𝔸}

/-- Only the action of the scheduled thread needs comparison. All
seven synchronization steps retain the literal scheduler. -/
theorem project_step (hs : RPoolStep N c m B d n) (hf : supp (𝔸 := 𝔸) (ρ m) ⊆ supp m)
    (act : ∀ i (k : S.Kind) (a : S.Arg k) κ b U,
      c.1.tree i = some (SSA.Tree.node ⟨.inl k, a⟩ κ) →
      N.ActStep ⟨k, (a, c.2.view i)⟩ m B (b, U) n → M.ActStep ⟨k, a⟩ (ρ m) B b (ρ n)) :
    M.PoolStep c.1 (ρ m) B d.1 (ρ n) :=
  Proofs.SSA.MixedSCBounds.project_step hs hf act

namespace Projection
variable {P : St 𝔸 S X × Views 𝔸 → Mem 𝔸 → Prop} (pr : Projection N M ρ P)
include pr

theorem reaches (h : P c m) (hr : RPoolReaches N c m d n) :
    M.PoolReaches c.1 (ρ m) d.1 (ρ n) ∧ P d n :=
  Proofs.SSA.MixedSCBounds.Projection.reaches pr h hr

/-- Preserve the binder, return, and projected final memory without renaming. -/
theorem exits {x : X} (h : P c m) (hr : RPoolExits N c m B x n) :
    M.PoolExits c.1 (ρ m) B x (ρ n) :=
  Proofs.SSA.MixedSCBounds.Projection.exits pr h hr

theorem diverges (h : P c m) (hr : RPoolDiverges N c m) : M.PoolDiverges c.1 (ρ m) :=
  Proofs.SSA.MixedSCBounds.Projection.diverges pr h hr

theorem deadlocks (hb : ∀ a z, N.step a z ≠ some ∅) (h : P c m) (hr : RPoolDeadlocks9BA N c m) :
    M.PoolDeadlocks c.1 (ρ m) :=
  Proofs.SSA.MixedSCBounds.Projection.deadlocks pr hb h hr

end Projection

end Silmaril.SSA.MixedSCBounds
