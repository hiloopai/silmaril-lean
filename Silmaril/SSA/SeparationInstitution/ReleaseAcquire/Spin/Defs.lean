module

public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Thms
public import Silmaril.SSA.RAModelBridge.Spin.Thms

/-!
# Release/acquire contracts implemented by private CAS words

The comparison observes actual faults, exits and finite prefixes.
For total correctness it counts advancing turns and retains the
possibility of a divergent thread. Failed probes are stuttering steps.
-/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.ReleaseAcquire.CAS

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.RAModelBridge
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

/-- The source divergence test with transitions restricted to turns
that advance the simulated scheduler. A bottom tree still diverges. -/
def AdvancingDivergence (root : A) (c : Spin.State A X) : Prop :=
  ∃ K : Spin.State A X → Prop, K c ∧ ∀ d, K d →
    (∃ i, d.pool.tree i = some ⊥) ∨ ∃ B e, Spin.Advance root d B e ∧ K e

/-- The framed, nominal postcondition is the one in the direct bridge.
Evaluate it on the heap after each actual private-word execution. -/
def Partial (root : A) (c : Spin.State A X) (frame : Heap A) (Q : Set (X × Heap A)) : Prop :=
  Certified root c.decode ∧ ¬ Spin.Faults root c ∧
    ∀ B x d, Spin.Exits root c B x d → ∃ B₁ x₁ h' w₁,
      Res.mk B (x, d.mem.heap) = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp frame) ∧
        Avoids B₁ Q ∧ Join h' frame w₁ ∧ (x₁, h') ∈ Q

/-- Includes completion at every private-word prefix, even one ending
in a failed probe. It allows infinite unfair repetition of probes. -/
def Progress (root : A) (c : Spin.State A X) : Prop :=
  ¬ AdvancingDivergence root c ∧
    ∀ B d, Spin.Run root c B d → ¬ (Std.model A).Mt.PoolStuck d.pool d.mem.heap ∧
      ∃ B' x e, Spin.Exits root d B' x e

def result (μ : Mode) (root : A) (c : Spin.State A X) (frame : Heap A)
    (Q : Set (X × Heap A)) : Prop :=
  match μ with
  | .part => Partial root c frame Q
  | .tot => Partial root c frame Q ∧ Progress root c

def execution (μ : Mode) (names : Finset A) :
    Native.Meaning (Start A) (Heap A) X ((Std.thr A).Tr X) :=
  fun s t pre post => ∀ h ∈ pre, s.admits names h →
    result μ s.root (Spin.encode (startAt s.root t s.memory)) s.frame (Native.post post)

end Silmaril.SSA.SeparationInstitution.ReleaseAcquire.CAS
