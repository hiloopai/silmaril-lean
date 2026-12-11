module

public import Silmaril.Calculi.ForspMetaTree.Thms
public import Silmaril.Calculi.ForspLisp.Thms

/-! # Lisp in Forsp in unbounded Forsp -/

public section
namespace Silmaril.Calculi.ForspMetaTree
open ForspLisp

/-- The Lisp budget remains data for the inner interpreter. The outer
interpreter needs no estimate of the number of inner Forsp transitions. -/
theorem lisp_iff (p : Profile) (n : Nat) (e : Datum) (t : State) :
    (∃ i, (ForspMeta.decode (runHost Host.rules (Host.handler p) i (Host.start n e))).bind
      Host.observe = some t) ↔ run p n (.start e) = t := by
  rw [observes_iff _ _ _ _ (fun _ => rfl), ← Host.observes_run_iff, observes_start_iff]

/-- All reachable Lisp states, including errors and live states. -/
theorem lisp_reaches_iff (p : Profile) (e : Datum) (t : State) :
    Reaches p (.start e) t ↔
      ∃ n i, (ForspMeta.decode (runHost Host.rules (Host.handler p) i (Host.start n e))).bind
        Host.observe = some t := by
  simp only [ForspLisp.reaches_iff, observes_start_iff, lisp_iff]

end Silmaril.Calculi.ForspMetaTree
