module

public import Silmaril.SSA.BasePreservation.CallDomain.Test.Defs
import Silmaril.Proofs.SSA.BasePreservation.CallDomain.Rejected

/-! An inhabited caller for which strengthening the full producer exit is impossible. -/

public section

namespace SSA.BasePreservation.CallDomain.Test

open Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg
open Coarse (Data)

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig}

/-- The original proof ends in replacement. All three premises omit replacement. -/
theorem original : Step (specs N) (HeapTypicality.effects N) (On (specs N) (HeapTypicality.effects N) NoReplace)
    .replace (site N).equation :=
  .replace (site N).r Proofs.producer (site N).nb (site N).exactPre (site N).uniquePost
    (fun x => ⟨x, rfl⟩) Proofs.left Proofs.right

theorem exposes : Live.Exposes (site N) (Subst.ofRen (Ren.wk (A := Addr))) :=
  Proofs.exposes

theorem inhabited (a : N) :
    emp ∈ (input (site N) (Subst.ofRen (Ren.wk (A := Addr)))).sat (((), .inl ()), a) :=
  Proofs.inhabited a

/-- The producer alone cannot promise the strengthened exit in any mode or at any grade. -/
theorem impossible (μ : Mode) (ε : Fx) :
    ¬ Proven (.reg μ (.arr Data (freshExit ((post N).substS (Subst.ofRen (Ren.wk (A := Addr))).lift.lift)) .one)
      ((branch N).wk (A := Addr)) .emp ε) :=
  Proofs.impossible μ ε

theorem no_last : ¬ Step (specs N) (HeapTypicality.effects N) Proven .replace (wk Addr (site N).equation) :=
  Proofs.no_last

/-- Reuse the original code and compare statements by changing just the first exhale. -/
theorem recovers (σ : Subst args Δ) : Proven (subst (heapSubst N) (site N).equation σ) :=
  Proofs.recovers σ

theorem weaken (A : sig.Ty) : Proven (wk A (site N).equation) :=
  wk_subst (site N).equation A ▸ recovers (Subst.ofRen (Ren.wk (A := A)))

end SSA.BasePreservation.CallDomain.Test
