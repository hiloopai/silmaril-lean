module

public import Silmaril.SSA.DeadlockOutcomes.Thms
public import Silmaril.SSA.FairPools.Thms

/-!
# Decision 30 beside the fair pool handler

Uses the existing `FairPools` schedules for Neel Krishnaswami's *SSA v2*.
Only the blocking observation is new. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.DeadlockOutcomes

open Nom FairPools

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]

/-- Either all threads are disabled in an unfinished pool, or the handler
selects a thread at an empty action. The last selection counts for the deadline rule. -/
def FairBlocked (M : Machine 𝔸 S W) (m : FairPools.Mode) (σ : St 𝔸 S X) (w : W) : Prop :=
  (∃ xs B τ v, History M (σ, w) xs B (τ, v) ∧ Allowed m xs ∧
    (¬ ∃ x, τ.Done x) ∧ ∀ i, ¬ τ.Enabled i) ∨
  ∃ τ v i, ∃ (k : S.Kind) (x : S.Arg k), ∃ κ,
    Selects M m (σ, w) τ v i ∧ τ.tree i = some (Tree.node ⟨.inl k, x⟩ κ) ∧
    M.step ⟨k, x⟩ v = some ∅

/-- The four observations under either of the existing deadline policies. -/
def fair (M : Machine 𝔸 S W) (m : FairPools.Mode) (σ : St 𝔸 S X) (w : W) :
    Set (Outcome (Res 𝔸 (X × W))) := {a | match a with
  | .exit r => ∃ B x v, FairPools.Exits M m (σ, w) B x v ∧ r = Res.mk B (x, v)
  | .diverge => FairPools.Diverges M m (σ, w)
  | .deadlock => FairBlocked M m σ w
  | .fault => FairPools.Faults M m (σ, w)}

end SSA.DeadlockOutcomes
