module

public import Silmaril.Semantics.MaurerSemantics.Defs
import Silmaril.Semantics.SOS.Thms
import Silmaril.Semantics.MaurerWP.Thms

public section

namespace Silmaril.Semantics.MaurerSemantics.Proofs

open MaurerWP
variable {α σ : Type*} (m : Model α σ)

private theorem closed :
    SOS.Closed (rules m) (fun j => run m j.1.1 j.1.2 = j.2) := by
  intro rule member premises
  cases member with
  | done s => rfl
  | undefined a w s h => simp [run_cons, h]
  | step a w s t r h =>
    simpa [run_cons, h] using premises ((w, t), r) (by simp)

private theorem complete (w : List α) (s : σ) :
    SOS.Derives (rules m) ((w, s), run m w s) := by
  induction w generalizing s with
  | nil => exact SOS.Derives.apply (R := rules m) (Rules.done s) (by simp)
  | cons a w ih =>
    cases h : m a s with
    | none =>
      rw [run_cons, h, Option.bind_none]
      exact SOS.Derives.apply (R := rules m) (Rules.undefined a w s h) (by simp)
    | some t =>
      rw [run_cons, h, Option.bind_some]
      exact SOS.Derives.apply (R := rules m) (Rules.step a w s t (run m w t) h) (by simpa using ih t)

theorem derives_iff (w : List α) (s : σ) (r : Option σ) :
    SOS.Derives (rules m) ((w, s), r) ↔ run m w s = r :=
  ⟨fun h => h.least (closed m), fun h => h ▸ complete m w s⟩

end Silmaril.Semantics.MaurerSemantics.Proofs
