module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Thread.PoolValidFirst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidFirst.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool

namespace V4b3f8f5b.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- A fitting start and validity give some extension of the names and a token option at which the
initial thread does not fault. -/
theorem ValidRuns.not_thrFault (hs : HasStart S X sem D p)
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) :
    ∃ (D₁ : Finset 𝔸) (o : Option Fml), D ⊆ D₁ ∧ ¬ ThrFault M sem D₁ c p o :=
  Ve04d168e.SC.Pool.Proofs.ValidRuns.not_thrFault hs hv

/-- A valid initial base action with a fitting start cannot fault on its own world. Its result set
may still be empty. -/
theorem ValidRuns.step_ne_none (hs : HasStart S X sem D p) {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hv : ValidRuns M sem Post (fun _ => ∅) D (Tree.node ⟨.inl k, v⟩ κ) p) :
    M.step ⟨k, v⟩ p.1 ≠ none := by
  obtain ⟨D₁, o, -, hnf⟩ := ValidRuns.not_thrFault hs hv
  exact not_thrFault_step hnf

end V4b3f8f5b.SC.Pool

end SSA

namespace SSA.SC.Pool.ValidRuns
export _root_.SSA.V4b3f8f5b.SC.Pool.ValidRuns (not_thrFault step_ne_none)
end SSA.SC.Pool.ValidRuns

namespace SSA.Pool.ValidRuns
export _root_.SSA.V4b3f8f5b.SC.Pool.ValidRuns (not_thrFault step_ne_none)
end SSA.Pool.ValidRuns
