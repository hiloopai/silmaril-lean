module

public import Silmaril.SSA.MixedSCBounds.Bounds.Thms
public import Silmaril.SSA.MixedSCBounds.Agreement.Thms

@[expose] public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV Silmaril.SSA.MixedSafety

variable {𝔸 F I X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 X]
  {El : I → Type} [∀ i, Nominal 𝔸 (El i)]

/-- At every reachable mixed configuration, test only threads
currently at a machine action. Only CAS can fail this test. -/
def Matches (c : St 𝔸 (signature 𝔸 F El) X × Views 𝔸) (m : Mem 𝔸) : Prop :=
  ∀ d n, RPoolReaches (pool 𝔸 F El) c m d n →
    ∀ i (k : (Atomic.asig 𝔸).Kind) (a : (Atomic.asig 𝔸).Arg k) κ,
    d.1.tree i = some (SSA.Tree.node ⟨.inl (.inl k), a⟩ κ) → CheckCAS k a (d.2.view i) n

end Silmaril.SSA.MixedSCBounds
