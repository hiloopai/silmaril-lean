module

public import Silmaril.SSA.MixedSCBounds.Projection.Defs

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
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
    M.PoolStep c.1 (ρ m) B d.1 (ρ n) := by
  cases hs with
  | base ht ha hd _ => exact .base ht (act _ _ _ _ _ _ ht ha) hd
  | fork ht hd _ hm => exact .fork ht hd (fun e => hm (hf e))
  | newlock ht hd _ hm => exact .newlock ht hd (fun e => hm (hf e))
  | join ht he => exact .join ht he
  | detach ht he => exact .detach ht he
  | acquire ht he => exact .acquire ht he
  | release ht he => exact .release ht he
  | destroy ht he => exact .destroy ht he

namespace Projection
variable {P : St 𝔸 S X × Views 𝔸 → Mem 𝔸 → Prop} (pr : Projection N M ρ P)
include pr

theorem reaches (h : P c m) (hr : RPoolReaches N c m d n) :
    M.PoolReaches c.1 (ρ m) d.1 (ρ n) ∧ P d n := by
  induction hr with
  | refl => exact ⟨.refl .., h⟩
  | step hs _ ih =>
    obtain ⟨ht, h'⟩ := pr.step h hs
    obtain ⟨hr, h''⟩ := ih h'
    exact ⟨.step ht hr, h''⟩

/-- Preserve the binder, return, and projected final memory without renaming. -/
theorem exits {x : X} (h : P c m) (hr : RPoolExits N c m B x n) :
    M.PoolExits c.1 (ρ m) B x (ρ n) := by
  induction hr with
  | done hd => exact .done hd
  | step hs _ ih =>
    obtain ⟨ht, h'⟩ := pr.step h hs
    exact .step ht (ih h')

theorem diverges (h : P c m) (hr : RPoolDiverges N c m) : M.PoolDiverges c.1 (ρ m) := by
  obtain ⟨D, hd, hs⟩ := hr
  refine ⟨fun s w => ∃ t z, D t z ∧ P t z ∧ s = t.1 ∧ w = ρ z, ⟨c, m, hd, h, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨t, z, hD, hP, rfl, rfl⟩
  rcases hs t z hD with hb | ⟨B, t', z', ht, hd'⟩
  · exact .inl hb
  · obtain ⟨he, hp'⟩ := pr.step hP ht
    exact .inr ⟨B, _, _, he, t', z', hd', hp', rfl, rfl⟩

theorem deadlocks (hb : ∀ a z, N.step a z ≠ some ∅) (h : P c m) (hr : RPoolDeadlocks9BA N c m) :
    M.PoolDeadlocks c.1 (ρ m) := by
  obtain ⟨t, z, ht, hd | ⟨_, _, _, _, _, hz⟩⟩ := hr
  · exact ⟨t.1, ρ z, (reaches pr h ht).1, .inl hd⟩
  · exact (hb _ _ hz).elim

end Projection

end Silmaril.Proofs.SSA.MixedSCBounds
