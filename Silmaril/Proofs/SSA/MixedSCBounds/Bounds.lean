module

public import Silmaril.SSA.MixedSCBounds.Upper.Thms
public import Silmaril.SSA.MixedSCBounds.Ghost.Thms
public import Silmaril.SSA.MixedSCBounds.Projection.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X]

private theorem keeps_chain {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {N : Machine 𝔸 (S.withView 𝔸) (Mem 𝔸)} {c d : St 𝔸 S X × Views 𝔸} {m n : Mem 𝔸}
    {B : Finset 𝔸} (hc : Atomic.Chain m) (hs : RPoolStep N c m B d n)
    (act : ∀ k (a : S.Arg k) V b U, N.ActStep ⟨k, (a, V)⟩ m B (b, U) n → Atomic.Chain n) :
    Atomic.Chain n := by
  cases hs with
  | base _ ha _ _ => exact act _ _ _ _ _ ha
  | fork | join | detach | newlock | acquire | release | destroy => exact hc

/-- The upper bound for the uninstrumented pool. -/
theorem atomic_projection :
    Projection (X := X) (Atomic.mach 𝔸) (flat 𝔸) logs (fun _ m => Atomic.Chain m) := by
  constructor
  intro c m B d n hc hs
  exact ⟨project_step hs (supp_logs m) (fun _ k a _ _ _ _ ha => flat_project k a hc ha),
    keeps_chain hc hs (fun k a V b U ha => hc.step k a V B b U n ha)⟩

variable (F : Type) [Nominal 𝔸 F] {I : Type} (El : I → Type) [∀ i, Nominal 𝔸 (El i)]

theorem pool_not_blocked (a : ((signature 𝔸 F El).withView 𝔸).Act) (m : Mem 𝔸) :
    (pool 𝔸 F El).step a m ≠ some ∅ := by
  obtain ⟨k, a, V⟩ := a
  cases k with
  | inl k => exact Atomic.not_blocked ⟨k, (a, V)⟩ m
  | inr g =>
    unfold pool
    erw [ghost_reply El (Atomic.mach 𝔸) (physical F) (auxiliary 𝔸 F) state_w1 g a V m]
    cases reply El g a (physical F m) <;> simp
    exact Set.singleton_ne_empty _

/-- S2 through all scheduler and ghost steps. The ghost reply
uses only the heap of last values. No safety premise is needed. -/
theorem mixed_projection :
    Projection (X := X) (pool 𝔸 F El) (observing F El (flat 𝔸) lastHeap) logs
      (fun _ m => Atomic.Chain m) := by
  constructor
  intro c m B d n hc hs
  refine ⟨project_step hs (supp_logs m) ?_, keeps_chain hc hs ?_⟩
  · intro i k a κ b U _ ha
    cases k with
    | inl k => exact flat_project k a hc ha
    | inr g =>
      obtain ⟨hB, _, he, hr⟩ := (ghost_step El _ _ _ state_w1).mp ha
      exact (observing_step ..).mpr ⟨hB, congrArg logs he, by rw [lastHeap_logs]; exact hr⟩
  · intro k a V b U ha
    cases k with
    | inl k => exact hc.step k a V B b U n ha
    | inr g => rw [((ghost_step El _ _ _ state_w1).mp ha).2.2.1]; exact hc

end Silmaril.Proofs.SSA.MixedSCBounds
