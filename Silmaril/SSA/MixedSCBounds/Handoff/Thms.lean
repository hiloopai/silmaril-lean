module

public import Silmaril.SSA.MixedSCBounds.Ghost.Thms
public import Silmaril.SSA.MixedSCBounds.Agreement.Thms
import Silmaril.Proofs.SSA.MixedSCBounds.Handoff

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV Silmaril.SSA.MixedSafety

variable {𝔸 F I X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 X]
  {El : I → Type} [∀ i, Nominal 𝔸 (El i)]
  {σ : St 𝔸 (signature 𝔸 F El) X} {vs : Views 𝔸} {m : Mem 𝔸}
  {i j : Thr 𝔸} {μ l : 𝔸} {h : Hist 𝔸}
  {r a : PUnit.{1} → SSA.Tree (thrSig 𝔸 (signature 𝔸 F El)).R X}

/-- Schedule release and acquire consecutively. If the releaser
has seen the latest write, the acquirer's view permits an ordinary
read and exactly the strong CAS replies and final heaps. -/
theorem handoff (hne : j ≠ i) (hl : σ.lk.val μ = some LockSt.held)
    (hr : σ.tree i = some (SSA.Tree.node ⟨.inr .release, μ⟩ r))
    (ha : σ.tree j = some (SSA.Tree.node ⟨.inr .acquire, μ⟩ a))
    (e : m.val l = some ⟨h⟩) (hv : h.lastTs ≤ (vs.view i).ts l) :
    ∃ c d, RPoolStep (pool 𝔸 F El) (σ, vs) m ∅ c m ∧ RPoolStep (pool 𝔸 F El) c m ∅ d m ∧
      d.1 = ((σ.setTree i (r .unit)).setLock μ .free |>.setTree j (a .unit)).setLock μ .held ∧
      d.2.view j = vs.view j ⊔ vs.view i ∧
      (pool 𝔸 F El).step ⟨.inl (.inl .read), (l, d.2.view j)⟩ m ≠ none ∧
      ∀ w u B b z, (sc 𝔸 F El).ActStep ⟨.inl (.inr .cas), (l, w, u)⟩ (erase m) B b z ↔
        ∃ U n, (pool 𝔸 F El).ActStep ⟨.inl (.inr .cas), ((l, w, u), d.2.view j)⟩ m B (b, U) n ∧ erase n = z :=
  Proofs.SSA.MixedSCBounds.handoff hne hl hr ha e hv

end Silmaril.SSA.MixedSCBounds
