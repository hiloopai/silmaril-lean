module

public import Silmaril.Machine.ArchFragment.Frames.Defs
import Silmaril.Proofs.Machine.ArchFragment.Frames

/-!
# Laws of widening

* `subset_put_apply`: `subset` puts the named registers and keeps the others.
* `subset_comp_widen`: framing the registers `P` through the larger subset `Q` is framing them
  directly. This is the coherence a layout needs for a common carrier.
* `widen_refl`, `widen_comp_widen`: widening is reflexive and transitive on the nose.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFrame

universe u v

variable {Reg : Type u} (V : Reg → Type v)

theorem subset_put_apply (P : Reg → Prop) [DecidablePred P] (regs : ∀ r, V r)
    (x : ∀ r : {r // P r}, V r) (r : Reg) :
    (subset V P).put regs x r = if h : P r then x ⟨r, h⟩ else regs r :=
  Proofs.Machine.ArchFragment.subset_put_apply V P regs x r

theorem subset_comp_widen (P Q : Reg → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ r, P r → Q r) : (subset V Q).comp (widen V h) = subset V P :=
  Proofs.Machine.ArchFragment.subset_comp_widen V P Q h

theorem widen_refl (P : Reg → Prop) [DecidablePred P] :
    widen V (P := P) (fun _ h => h) = RegisterFrame.id _ :=
  Proofs.Machine.ArchFragment.widen_refl V P

theorem widen_comp_widen {P Q R : Reg → Prop} [DecidablePred P] [DecidablePred Q]
    (hpq : ∀ r, P r → Q r) (hqr : ∀ r, Q r → R r) :
    (widen V hqr).comp (widen V hpq) = widen V fun r h => hqr r (hpq r h) :=
  Proofs.Machine.ArchFragment.widen_comp_widen V hpq hqr

end Silmaril.Machine.RegisterFrame
