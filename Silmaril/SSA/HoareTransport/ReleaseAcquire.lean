module

public import Silmaril.SSA.HoareTransport.Frontends
public import Silmaril.SSA.TypedHoare.ReleaseAcquire.Thms
import Silmaril.Proofs.SSA.HoareTransport.ReleaseAcquire

/-!
# Transport of an entire SSA frontend to release/acquire

The per-triple bridge is `TypedHoare.ReleaseAcquire`. One visibility
test per program suffices for *both* judgments and every postcondition.
This is a conditional comparison of the existing schedulers and memories.
-/

@[expose] public section

noncomputable section

namespace Silmaril.SSA.HoareTransport.CertifiedFrontend

open _root_.SSA _root_.SSA.Nom
open Logic.Hoare.Typed Logic.Hoare.Transport TypedHoare
open SeparationInstitution.ReleaseAcquire (CertifiedOn)
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]
  (F : Frontend (Concurrent.Region (Std.thr A))) {i : F.program.Input} {o : F.program.Output}
  {p : Set ((Std.model A).env (F.context i) × Heap A)} {r : F.program.Code i o}
  {q : (Std.model A).env (F.context i) → Set ((Std.model A).lab (F.exits o) × Heap A)}

/-- Check every admitted memory, root and frame at inputs where the
unrestricted machine satisfies its liberal contract with postcondition true. -/
def Compatible : Prop :=
  ∀ {i o} (r : F.program.Code i o) γ, CertifiedOn (supp γ) ((F.lower r).den γ)
    (slice (wlp (Concurrent.logic F) r (fun _ => Set.univ)) γ)

/-- Weakening to truth always works, even without arbitrary postcondition
monotonicity. Hence every valid precondition lies inside the tested WLP. -/
theorem certified (h : Compatible F) (s : PartialCorrectness (Concurrent.logic F) p r q) :
    ∀ γ, CertifiedOn (supp γ) ((F.lower r).den γ) (slice p γ) :=
  fun γ m a hp => h r γ m a (partial_iff_le_wlp.mp (Proofs.partial_univ F s) hp)

/-- The identity on syntax, input states and postconditions. Each
release/acquire memory still has to pass its visibility test. -/
def transfer (h : Compatible F) :
    Refinement (Concurrent.logic F) (ReleaseAcquire.logic F) where
  input := id
  output := id
  code := id
  pre := id
  post := id
  pre_mono := fun h => h
  post_mono := fun h => h
  mapPartial s := (ReleaseAcquire.partial_transfer_iff F s).mpr (certified F h s)
  mapTotal s := (ReleaseAcquire.total_transfer_iff F s).mpr (certified F h s.1)

/-- Preserving just the liberal contracts already forces the visibility
test. The same test then suffices for total transport. -/
theorem compatible_iff :
    Compatible F ↔ ∀ {i o} p (r : F.program.Code i o) q,
      PartialCorrectness (Concurrent.logic F) p r q →
        PartialCorrectness (ReleaseAcquire.logic F) p r q :=
  ⟨fun h {_ _} _ _ _ => (transfer F h).mapPartial, fun h {_ _} r γ =>
    (ReleaseAcquire.partial_transfer_iff F wlp_valid).mp (h _ r _ wlp_valid) γ⟩

/-- Lowering syntax within release/acquire needs no scheduler comparison. -/
def lower : Refinement (ReleaseAcquire.logic F)
    (ReleaseAcquire.logic (Concurrent.refined (Std.thr A))) :=
  lowering F.program (ReleaseAcquire.logic (Concurrent.refined (Std.thr A)))
    F.context F.exits F.lower

theorem lower_exact : Exact (lower F) :=
  lowering_exact F.program (ReleaseAcquire.logic (Concurrent.refined (Std.thr A)))
    F.context F.exits F.lower

/-- If all native regions are compatible, so are all their frontends. -/
theorem compatible_lower (h : Compatible (Concurrent.refined (Std.thr A))) : Compatible F :=
  fun {_ _} r γ => h (F.lower r) γ

theorem lower_transfer (h : Compatible (Concurrent.refined (Std.thr A))) :
    (lowerConcurrent F).comp (transfer _ h) =
      (transfer F (compatible_lower F h)).comp (lower F) := rfl

end Silmaril.SSA.HoareTransport.CertifiedFrontend
