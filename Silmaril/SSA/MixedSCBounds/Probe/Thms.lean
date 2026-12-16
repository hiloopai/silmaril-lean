module

public import Silmaril.SSA.MixedSCBounds.Probe.Defs
public import Silmaril.SSA.MixedSCBounds.Refinement.Defs
import Silmaril.Proofs.SSA.MixedSCBounds.Probe

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV
variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [NomSepAlg 𝔸 W]
  {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {N : Machine 𝔸 (S.withView 𝔸) W}
  {k : S.Kind} {a : S.Arg k} {b : S.Ret k} {V : RA.View 𝔸} {m n : W} {B : Finset 𝔸}

theorem probe_exits (ha : M.ActStep ⟨k, a⟩ m ∅ b n) : M.PoolExits (probe 𝔸 S k a) m ∅ b n :=
  Proofs.SSA.MixedSCBounds.probe_exits ha

theorem probe_exit_step (hx : M.PoolExits (probe 𝔸 S k a) m B b n) : M.ActStep ⟨k, a⟩ m B b n :=
  Proofs.SSA.MixedSCBounds.probe_exit_step hx

theorem probe_ra_exits {U : RA.View 𝔸} (ha : N.ActStep ⟨k, (a, V)⟩ m ∅ (b, U) n) :
    RPoolExitsV N (probe 𝔸 S k a, Views.init V) m ∅ b U n :=
  Proofs.SSA.MixedSCBounds.probe_ra_exits ha

theorem probe_ra_exit_step {U : RA.View 𝔸} (hx : RPoolExitsV N (probe 𝔸 S k a, Views.init V) m B b U n) :
    N.ActStep ⟨k, (a, V)⟩ m B (b, U) n :=
  Proofs.SSA.MixedSCBounds.probe_ra_exit_step hx

/-- A single nonfaulting instruction has no faulting schedule. -/
theorem probe_ra_safe (hn : N.step ⟨k, (a, V)⟩ m ≠ none) :
    ¬ RPoolFaults N (probe 𝔸 S k a, Views.init V) m :=
  Proofs.SSA.MixedSCBounds.probe_ra_safe hn

/-- A single nonfaulting instruction has no faulting schedule. -/
theorem probe_safe (hn : M.step ⟨k, a⟩ m ≠ none) :
    ¬ M.PoolFaults (probe 𝔸 S k a) m :=
  Proofs.SSA.MixedSCBounds.probe_safe hn

theorem probe_ra_faults (hf : N.step ⟨k, (a, V)⟩ m = none) :
    RPoolFaults N (probe 𝔸 S k a, Views.init V) m :=
  Proofs.SSA.MixedSCBounds.probe_ra_faults hf

open Silmaril.SSA.MixedSafety
variable {F I : Type} [Nominal 𝔸 F] {El : I → Type} [∀ i, Nominal 𝔸 (El i)]

/-- In a singleton action test the local premise suffices for
every reachable configuration. After the step the pool is done. -/
theorem probe_matches (k : (Atomic.asig 𝔸).Kind) (a : (Atomic.asig 𝔸).Arg k)
    {z : Mem 𝔸} (hm : CheckCAS k a V z) :
    Matches (X := (Atomic.asig 𝔸).Ret k) (probe 𝔸 (signature 𝔸 F El) (.inl k) a, Views.init V) z :=
  Proofs.SSA.MixedSCBounds.probe_matches k a hm

end Silmaril.SSA.MixedSCBounds
