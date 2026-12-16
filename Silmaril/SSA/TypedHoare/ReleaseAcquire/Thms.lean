module

public import Silmaril.SSA.TypedHoare.ReleaseAcquire.Defs
import Silmaril.Proofs.SSA.TypedHoare.ReleaseAcquire

/-! # Exact release/acquire weakest preconditions and soundness -/

public section

namespace Silmaril.SSA.TypedHoare.ReleaseAcquire

open _root_.SSA SSA.Nom SSA.Ref SSA.SepAlg SSA.RAModelBridge Silmaril.Logic.Hoare.Typed
open SeparationInstitution.ReleaseAcquire (Start Runs runs_iff CertifiedOn Standard)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Admissibility never makes a triple vacuous at an owned input.
Some initial history and compatible frame reserve all required names. -/
theorem entry_exists (root : A) (names : Finset A) (h : Heap A) :
    ∃ m : Start A, m.root = root ∧ m.admits names h :=
  Proofs.entry_exists root names h

variable (F : Frontend (Concurrent.Region (Std.thr A))) {i : F.program.Input} {o : F.program.Output}
  {p : Set ((Std.model A).env (F.context i) × Heap A)} {r : F.program.Code i o}
  {q : (Std.model A).env (F.context i) → Set ((Std.model A).lab (F.exits o) × Heap A)}

theorem partial_iff :
    PartialCorrectness (logic F) p r q ↔
      ∀ γ, Runs .part (supp γ) ((F.lower r).den γ) (slice p γ) (q γ) :=
  Proofs.partial_iff F

theorem total_iff :
    TotalCorrectness (logic F) p r q ↔
      ∀ γ, Runs .tot (supp γ) ((F.lower r).den γ) (slice p γ) (q γ) :=
  Proofs.total_iff F

/-- Once a scheduled triple is known, the visibility certificate
at every admissible start is necessary and sufficient for transfer. -/
theorem partial_transfer_iff (h : PartialCorrectness (Concurrent.logic F) p r q) :
    PartialCorrectness (logic F) p r q ↔
      ∀ γ, CertifiedOn (supp γ) ((F.lower r).den γ) (slice p γ) :=
  ⟨fun t γ => ((partial_iff F).mp t γ).certified,
    fun k => (partial_iff F).mpr fun γ =>
      Standard.transfer ((Concurrent.le_wlp_iff F).mp (partial_iff_le_wlp.mp h) γ) (k γ)⟩

theorem total_transfer_iff (h : TotalCorrectness (Concurrent.logic F) p r q) :
    TotalCorrectness (logic F) p r q ↔
      ∀ γ, CertifiedOn (supp γ) ((F.lower r).den γ) (slice p γ) :=
  ⟨fun t γ => ((total_iff F).mp t γ).certified,
    fun k => (total_iff F).mpr fun γ =>
      Standard.transfer ((Concurrent.le_wp_iff F).mp (total_iff_le_wp.mp h) γ) (k γ)⟩

/-- A total weakest precondition implies the bridge result from every
admissible start, including freedom from stuck states and completion
from every reachable prefix. -/
theorem wp_at (ht : p ≤ wp (logic F) r q)
    {γ : (Std.model A).env (F.context i)} {h : Heap A} (hp : (γ, h) ∈ p)
    (m : Start A) (ha : m.admits (supp γ) h) :
    Total m.root (startAt m.root ((F.lower r).den γ) m.memory) m.frame (q γ) :=
  runs_iff.mp ((total_iff F).mp (total_iff_le_wp.mpr ht) γ) m h hp ha

variable {P : CAssn (Std.thr A) (F.context i)} {L : LTyR (Std.thr A).parts (F.context i) (F.exits o)}

theorem of_valid (v : CValidReg L (F.lower r) P) (hp : p ⊆ Concurrent.entry P) :
    PartialCorrectness (logic F) p r (Concurrent.exit L) :=
  Proofs.of_valid F v hp

theorem of_valid_total (v : CValidRegT L (F.lower r) P)
    (hp : p ⊆ Concurrent.entry P) (hd : Concurrent.Discharged L) :
    TotalCorrectness (logic F) p r (Concurrent.exit L) :=
  Proofs.of_valid_total F v hp hd

/-- Standard CSL derivations justify both release/acquire judgments. -/
instance sound (E : CEffAlg (Std.thr A)) (Ax : CAx (Std.thr A)) : Sound (proofs F E Ax) :=
  Proofs.sound F E Ax

theorem close_wlp :
    Concurrent.entry (Open.wlp (F.lower r) L) ≤ wlp (logic F) r (Concurrent.exit L) :=
  partial_iff_le_wlp.mp (of_valid F Open.wlp_valid le_rfl)

theorem close_wp (hd : Concurrent.Discharged L) :
    Concurrent.entry (Open.wp (F.lower r) L) ≤ wp (logic F) r (Concurrent.exit L) :=
  total_iff_le_wp.mp (of_valid_total F Open.wp_valid le_rfl hd)

end Silmaril.SSA.TypedHoare.ReleaseAcquire
